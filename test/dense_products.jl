using Test, Intval2Lean
using IntervalArithmetic: bareinterval, interval, inf, sup

@testset "signed interval packing and center-radius products" begin
    a = [(-2,0) (0,3) (-2,3); (2,5) (-4,-1) (-1,1)]
    b = [(1,3) (-3,-1); (-1,2) (0,3); (-2,1) (-4,1)]
    function hull(i,j)
        ends = map(axes(a,2)) do k
            products = [x*y for x in a[i,k], y in b[k,j]]
            extrema(products)
        end
        (sum(first,ends),sum(last,ends))
    end
    c = [hull(i,j) for i in axes(a,1),j in axes(b,2)]
    packed = product_proof(a,b,c;backend=:packed)
    lazy = center_radius_product(a,b)
    quant = center_radius_product(a,b;centers=:quantized,bits=4,block=(1,2))
    shifted = center_radius_product(a,b;centers=:zero)
    @test packed.result == Intval2Lean.asbounds.(c)
    for p in (lazy,quant,shifted), i in axes(a,1), j in axes(b,2)
        z = p.result[i,j]
        @test z.lo <= first(c[i,j]) <= last(c[i,j]) <= z.hi
    end
    @test !occursin("termBounds",lazy.source)
    custom = center_radius_product(a,b;centers=(first.(a),last.(b)))
    @test verify([packed,lazy,quant,shifted,custom])
    @test_throws DimensionMismatch center_radius_product(a,b;centers=(b,a))
    @test verify(center_radius_product(reshape([(1//3,1//2)],1,1),fill(-2,1,1);
                                      result=fill((-1,-2//3),1,1)))
    narrow = copy(c)
    narrow[2,1] = (first(c[2,1])+1,last(c[2,1]))
    @test_throws ProcessFailedException verify(product_proof(a,b,narrow;backend=:packed))
    @test_throws ProcessFailedException verify(center_radius_product(fill((1,2),1,1),fill((1,2),1,1);
                                                                   result=fill((1,4),1,1)))
    # Modify a right-hand precomputed score while preserving the literal endpoints.
    badsrc = replace(packed.source,r"(, \()(\(?-?0x[0-9a-f]+\)?)(, )" => s"\g<1>999999\g<3>";count=1)
    @test badsrc != packed.source
    @test_throws ProcessFailedException verify(Formalization(:mul,packed.result,badsrc))
    @test_throws DimensionMismatch center_radius_product(a,a)
    @test_throws ArgumentError center_radius_product(zeros(0,1),ones(1,1))
    @test_throws ArgumentError center_radius_product(fill(Inf,1,1),ones(1,1))
    @test_throws ArgumentError center_radius_product(a,b;centers=:quantized,bits=1)
    @test_throws ArgumentError center_radius_product(a,b;centers=:quantized,block=(1,0))
    @test_throws ArgumentError write_packed_product("unused",zeros(Int,0,1),ones(Int,1,1),zeros(Int,0,1))

    # Decode actual Julia endpoint bits in the kernel. Include signed zero,
    # the smallest subnormal, a negative normal and a non-dyadic rational input.
    tiny = nextfloat(0.0)
    left = [bareinterval(-0.0,tiny) bareinterval(-0.1,0.1);
            bareinterval(-1.0,0.5) bareinterval(0.0,0.0);
            bareinterval(3.0,4.0) bareinterval(-2.0,1.0)]
    right = reshape([(1//3,1//2),(1//2,2//3)],2,1)
    target = center_radius_product(left,right)
    ref = target.result[1,1]
    leftcopy = copy(left)
    left[1,1] = bareinterval(5.0,6.0)
    @test target.result[1,1] == ref
    packed_rational = product_proof(leftcopy,right,collect(target.result);backend=:packed)
    @test verify(packed_rational)
    mktempdir() do tmp
        for group in (nothing,2)
            dir = joinpath(tmp,"structured_"*string(group))
            bundle = write_center_radius_product(dir,leftcopy,right;rows_per_module=group)
            source = joinpath(dir,last(bundle.modules)*".lean")
            open(source,"a") do io
                println(io,"open Intval2Lean.Generated.Case_CenterProduct")
                println(io,"example : inputA 0 0 = ⟨0,1 / 2^1074⟩ := by decide +kernel")
                println(io,"example : inputA 0 1 = ⟨-3602879701896397 / 2^55,3602879701896397 / 2^55⟩ := by decide +kernel")
                println(io,"example : inputA 2 0 = ⟨3,4⟩ := by decide +kernel")
                println(io,"example : inputB 0 0 = ⟨1/3,1/2⟩ := by decide +kernel")
                println(io,"example : output 0 0 = ",Intval2Lean.lit(ref)," := by decide +kernel")
            end
            @test verify(bundle)
            file = first(filter(f->endswith(f,".a7"),readdir(dir;join=true)))
            open(file,"a") do io
                write(io,0x00)
            end
            @test_throws ErrorException verify(bundle)
        end
        bundle = write_packed_product(joinpath(tmp,"packed"),a,b,c;rows_per_module=1)
        # Compare the theorem's three decoded matrices with ordinary Lean matrix
        # literals independently of the row ordering, signs and packing widths.
        open(joinpath(bundle.directory,last(bundle.modules)*".lean"),"a") do io
            println(io,"namespace Intval2Lean.Generated.Case_PackedProduct")
            for (label,data) in (("inputA",a),("inputB",b),("output",c))
                ref = label*"Literal"
                Intval2Lean.boxesdef(io,ref,Intval2Lean.asbounds.(data))
                for i in axes(data,1), j in axes(data,2)
                    coords = "$(i-1) $(j-1)"
                    println(io,"example : ($label $coords : Box) = $ref $coords := by decide +kernel")
                end
            end
            println(io,"end Intval2Lean.Generated.Case_PackedProduct")
        end
        @test verify(bundle)
    end
end

@testset "public product example and independent session requests" begin
    A = [interval(1.249,1.25) interval(0.249,0.25);
         interval(0.249,0.25) interval(1.249,1.25)]
    B = [interval(-0.002,0.002) interval(-0.001,0.001);
         interval(-0.001,0.001) interval(-0.002,0.002)]
    C = A*B
    p = product_proof(A,B,C;name="SquareProduct")
    @test p.result == Intval2Lean.asbounds.(C)
    mktempdir() do dir
        path = write_lean(joinpath(dir,"SquareProduct.lean"),p)
        @test read(path,String) == read(joinpath(@__DIR__,"..","examples","SquareProduct.lean"),String)
    end
    with_verifier() do session
        @test verify(session,p)
        smaller = copy(C)
        smaller[1,1] = interval(0,0)
        @test_throws ErrorException verify(session,product_proof(A,B,smaller;name="SquareProduct"))
        @test verify(session,p)
        @test verify(session,scalar_proof(:abs,(-2,3);result=(0,3)))
    end
end
