# Full external numerical GEMM, timed independently of Lean. Eight entries also
# compare the exact midpoint formula with both outward-rounded reference methods.
include("dense_product.jl")
function reference(n)
    rng = Xoshiro(0x1a7021)
    decorated(a) = interval.(inf.(a),sup.(a))
    A,B = decorated(factor(n,rng,"medium")),decorated(factor(n,rng,"medium"))
    A[1:2,1:2]*B[1:2,1:2]
    seconds = @elapsed C = A*B
    ratio = 0.0
    contained = 0
    for _ in 1:8
        i,j = rand(rng,1:n),rand(rng,1:n)
        z = Intval2Lean.synthesize_center_product(A[i:i,:],B[:,j:j],:midpoint,8,nothing)[1,1]
        c = Intval2Lean.asbounds(C[i,j])
        ratio = max(ratio,Float64((z.hi-z.lo)/(c.hi-c.lo)))
        contained += c.lo <= z.lo && z.hi <= c.hi
    end
    @printf("%d\t%.6f\t%d\t%.10g\n",n,seconds,contained,ratio)
end
if abspath(PROGRAM_FILE) == @__FILE__
    println("n\tfull_IA_product_s\tsample_contained_of_8\tmax_sample_width_ratio")
    foreach(reference,parse.(Int,ARGS))
end
