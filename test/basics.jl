using LinearAlgebra: Diagonal
using SparseArrays: spdiagm

@testset "scalar domains, interval sets, and complex rectangles" begin
    cases = Formalization[]
    for (op,value) in ((:inf,-2),(:sup,4),(:mid,1),(:radius,3),(:width,6),(:mag,4),(:mig,0))
        push!(cases,formalize(op,(-2,4);result=value))
    end
    for (op,value) in ((:intersection,1),(:hull,(0,2)),(:distance,1),(:subset,true),
                       (:interior,true),(:overlap,true),(:disjoint,false))
        push!(cases,formalize(op,1,(0,2);result=value))
    end
    push!(cases,formalize(:intersection,1,2;result=nothing), formalize(:contains,(0,2),3;result=false))
    for (op,domain,answer) in ((:asin,(-1,1),(-2,2)),(:acos,(0,1//2),(1,2)),(:acosh,(2,3),(1,2)),
            (:abs,(-2,3),(0,3)),(:sqrt,(4,9),(2,3)),(:reciprocal,(-4,-2),(-1//2,-1//4)),
            (:sin,0,0),(:cos,0,1),(:tan,0,0),(:tanh,0,0),(:sinc,0,1),(:exp,0,1),
            (:log,1,0),(:atan,(-1,1),(-2,2)),(:asinh,(-1,1),(-2,2)),(:atanh,0,(-1,1)),
            (:erf,(-1,1),(-1,1)),(:sinh,0,0),(:cosh,0,1))
        push!(cases,scalar_proof(op,domain;result=answer))
    end
    push!(cases,scalar_proof(:power,(-2,3);power=3,result=(-8,27)),scalar_proof(:power,(-3,2);power=2,result=(0,9)))
    a=ComplexBox(3,4); b=ComplexBox(1,-2)
    for (op,res) in ((:add,4+2im),(:sub,2+6im),(:mul,11-2im),(:divide,-1+2im))
        push!(cases,formalize(op,a,b;result=res))
    end
    for (op,res) in ((:abs,5),(:abs2,25),(:conj,3-4im),(:neg,-3-4im))
        push!(cases,formalize(op,a;result=res))
    end
    push!(cases,formalize(:bisect,(-3,1);result=[(-3,-1),(-1,1)]),formalize(:midrad,2,3;result=(-1,5)),
          formalize(:infsup,-1,3;result=(-1,3)),scalar_proof(:power,(-2,-1);power=-2,result=(1//4,1)))
    @test verify(cases)
    @test_throws DomainError scalar_proof(:divide,1,(-1,1);result=(-100,100))
    @test_throws DomainError scalar_proof(:acos,(0,2);result=(0,4))
    @test_throws DomainError scalar_proof(:log,(0,1);result=(-4,4))
    @test_throws DomainError complex_proof(:div,a,ComplexBox((-1,1),0);result=a)
    @test_throws ProcessFailedException verify(formalize(:subset,(0,2),(0,1);result=true))
    @test_throws ProcessFailedException verify(scalar_proof(:tan,(1,2);result=(-100,100)))
end

@testset "matrix functions, operators, and tight spectral bounds" begin
    A=[1 2;0 -3]; D=Diagonal([3,4]); S=[0 1;1 0]
    p=Formalization[norm_proof(D,5),opnorm_proof(D,4),norm_proof([-3,4],5),
        opnorm_proof([3 1;0 2],(81//25,327//100)),
        opnorm_proof(fill(1,2,2),2;vector=[1,1]),opnorm_proof([1 1;1 -1],(1,3//2)),
        formalize(:opnorm,A;result=5,p=1),formalize(:opnorm,A;result=3,p=Inf),
        norm_proof(A,6;p=1),norm_proof(A,3;p=Inf),dot_proof([1,2],[-1,3],5),
        formalize(:divide,[2,3],[-1,2];result=[-2,3//2]),scale_proof([2,3],-2,[-4,-6]),
        map_proof(:min,[2,3],[4,1];result=[2,1]),map_proof(:max,[2,3],[4,1];result=[4,3]),
        map_proof(:square,UniformMatrix(17,23,(-2,4));result=UniformMatrix(17,23,(0,16))),
        transpose_proof(A,permutedims(A)),matvec_proof(A,[1,2],[5,-6]),outer_proof([2,3],[-1,2],[-2 4;-3 6]),
        solve_proof(A,[3,-3],[1,1]),inverse_proof(S,S),psd_proof([2 -1;-1 1]),pd_proof([2 -1;-1 1];margin=1//4),
        condition_proof(Diagonal([1,2]),Diagonal([1,1//2]),2;normA=2,normInv=1),
        eigen_proof([0 -1;1 0],ComplexBox((-1,1),(-1,1))),
        determinant_proof([0 1 2; 2 1 0; 1 0 1],-4),
        determinant_proof(fill((-1,1),2,2),(-2,2);method=:laplace),
        determinant_proof(Diagonal(fill(1,16384)),1)]
    for (op,res) in ((:trace,-2),(:sum,0),(:mean,0),(:minimum,-3),(:maximum,2))
        push!(p,formalize(op,A;result=res))
    end
    @test verify(p)
    @test proof_info(p[1]).result_size==()
    @test_throws DimensionMismatch determinant_proof(ones(Int,2,3),1)
    @test_throws ProofWitnessUnavailable psd_proof([1 2;2 1])
    @test_throws ProcessFailedException verify(norm_proof(D,4))
    @test_throws ProcessFailedException verify(determinant_proof(S,1))
end

@testset "expressions, derivatives, integration, and TOML" begin
    xy=(x=(1,2),y=(3,4))
    grad=gradient_proof(:(x*y),xy,[(3,4),(1,2)])
    @test grad.operation===:gradient && size(grad.result)==(2,)
    @test verify([expression_proof(:(x*y+log(x)),xy,(3,9)),grad,
        jacobian_proof([:(x*y),:(x+y)],xy,[(3,4) (1,2);(1,1) (1,1)]),
        polynomial_proof([1,(-1,0),2],(1,2),(2,9)),polynomial_proof([1],(0,2),1),
        integral_proof(:(x^2),(0,1),(1//4,2//5)),root_proof(:(x^2-2),(1,2)),
        read_claim(joinpath(@__DIR__,"../examples/norm.toml")),
        read_claim(joinpath(@__DIR__,"../examples/derivative.toml"))])
    @test_throws ArgumentError expression_proof(:(read(x)),xy,(0,1))
    @test_throws ArgumentError expression_proof(:(x+z),xy,(0,1))
    @test_throws ProcessFailedException verify(derivative_proof(:(x*y),xy,0))
    @test_throws ProcessFailedException verify(root_proof(:(x^2+1),(1,2)))
    @test_throws ProcessFailedException verify(expression_proof(:(1/x),(x=(-1,1),),(-100,100)))
    mktempdir() do dir
        file=joinpath(dir,"Audit.lean")
        write(file,"import Intval2Lean.Audit\naxiom untrusted : False\ntheorem result : False := untrusted\n#intval2lean_check result\n")
        @test !success(Cmd(`lake env lean $file`;dir=dirname(@__DIR__)))
    end
end

@testset "downstream Mathlib imports" begin
    @test success(`$(Base.julia_cmd()) --project=$(dirname(@__DIR__)) $(joinpath(@__DIR__,"../examples/mathlib.jl"))`)
end
