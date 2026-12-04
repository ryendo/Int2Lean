# Generate one deterministic certificate. The Python driver measures each process separately.
using IntervalArithmetic, Intval2Lean, Random, Printf
using LinearAlgebra: BLAS
BLAS.set_num_threads(1)

function factor(n,rng,regime)
    width = Dict("narrow"=>1e-6,"medium"=>1e-2,"wide"=>1.0)[regime]
    map(CartesianIndices((n,n))) do _
        c = 2rand(rng)-1
        r = width*(0.5+rand(rng))
        bareinterval(c-r,c+r)
    end
end
natural(A,B,i,j) = sum(A[i,k]*B[k,j] for k in axes(A,2))

function generate(path,A,B,method)
    if method == "midpoint"
        write_center_radius_product(path,A,B;name="Dense")
    elseif method == "inline"
        p = center_radius_product(A,B;name="Dense")
        mkdir(path)
        write_lean(joinpath(path,"Intval2LeanCase_Dense.lean"),p)
    elseif method == "ia-packed"
        generate_explicit(path,A,B,A*B,method)
    elseif method in ("radix","point-dense")
        generate_explicit(path,A,B,A*B,method)
    else
        c = [natural(A,B,i,j) for i in axes(A,1), j in axes(B,2)]
        generate_explicit(path,A,B,c,method)
    end
end

function generate_explicit(path,A,B,C,method)
    backend = method=="point-dense" ? :dense : method=="ia-packed" ? :packed : Symbol(method)
    p = product_proof(A,B,C;name="Dense",backend)
    mkdir(path)
    write_lean(joinpath(path,"Intval2LeanCase_Dense.lean"),p)
end

function run_case(out,method,regime,n; samples=8)
    rng = Xoshiro(0x1a7021)
    inputs = @elapsed begin
        A = factor(n,rng,regime)
        B = factor(n,rng,regime)
        if method == "ia-packed"
            A,B = interval.(inf.(A),sup.(A)),interval.(inf.(B),sup.(B))
        elseif method in ("radix","point-dense")
            point(x) = round(Int,32*(inf(x)+sup(x))/2)
            A,B = point.(A),point.(B)
        end
    end
    # Same element type and compilation path as the measured call.
    mktempdir() do d
        generate(joinpath(d,"warm"),A[1:1,1:1],B[1:1,1:1],method)
    end
    reference = 0.0
    ratio = 1.0
    if method in ("midpoint","inline")
        generation = @elapsed generate(out,A,B,method)
        # Compare true mathematical widths exactly for the structured result. The
        # independently evaluated IA dot uses outward-rounded binary64 endpoints.
        # Only the selected entries are evaluated in this diagnostic.
        coords = [(rand(rng,1:n),rand(rng,1:n)) for _ in 1:samples]
        reference = @elapsed refs = [natural(A,B,i,j) for (i,j) in coords]
        ratio = maximum(zip(coords,refs)) do ((i,j),ref)
            dot = Intval2Lean.synthesize_center_product(A[i:i,:],B[:,j:j],:midpoint,8,nothing)
            z = dot[1,1]
            Float64((z.hi-z.lo)/(Intval2Lean.Q(sup(ref))-Intval2Lean.Q(inf(ref))))
        end
    else
        reference = @elapsed c = method in ("radix","point-dense","ia-packed") ? A*B :
            [natural(A,B,i,j) for i in 1:n,j in 1:n]
        generation = @elapsed generate_explicit(out,A,B,c,method)
    end
    @printf("inputs_s=%.6f reference_s=%.6f generate_s=%.6f ratio=%.10g\n",inputs,reference,generation,ratio)
end

if abspath(PROGRAM_FILE) == @__FILE__
    length(ARGS)==4 || error("usage: dense_product.jl NEW_DIR METHOD REGIME ORDER")
    run_case(ARGS[1],ARGS[2],ARGS[3],parse(Int,ARGS[4]))
end
