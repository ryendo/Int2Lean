# Compare enclosures on identical sampled dot products without treating samples as a certificate.
include("dense_product.jl")

# For P,Q >= 0 on K, either ||P||_1 ||Q||_∞ or ||P||_∞ ||Q||_1
# bounds their scalar product. Group size one gives the exact residual product.
function block_radius(x,y,group)
    blocks = Iterators.partition(eachindex(x),group)
    radius = zero(Intval2Lean.Q)
    for ix in blocks
        function factors(vals)
            boxes = Intval2Lean.asbounds.(vals)
            abs.([(v.hi+v.lo)/2 for v in boxes]), [(v.hi-v.lo)/2 for v in boxes]
        end
        c,u = factors(x[ix])
        d,v = factors(y[ix])
        majorant(p,q) = min(sum(p)*maximum(q),maximum(p)*sum(q))
        radius += majorant(c,v)+majorant(u,d)+majorant(u,v)
    end
    radius
end

function compare_centers(n=64,samples=8)
    println("regime\tmethod\tbits\tblock\tmax_sample_width_ratio")
    for regime in ("narrow","medium","wide")
        rng = Xoshiro(0x1a7021)
        A,B = factor(n,rng,regime),factor(n,rng,regime)
        coords = [(rand(rng,1:n),rand(rng,1:n)) for _ in 1:samples]
        q = Intval2Lean.Q
        refs = map(coords) do (i,j)
            z = natural(A,B,i,j)
            (q(sup(z))-q(inf(z)))/2
        end
        function report(method,bits,block,radii)
            @printf("%s\t%s\t%d\t%s\t%.9g\n",regime,method,bits,block,maximum(Float64.(radii ./ refs)))
        end
        for method in (:midpoint,:zero,:quantized)
            settings = method===:quantized ? [(b,h) for b in (4,6,8,12,16) for h in ((n,n),(1,n),(n,1),(16,16))] : [(0,(n,n))]
            for (bits,shape) in settings
                p = Intval2Lean.synthesize_center_product(A,B,method,bits,shape)
                radii = map(coords) do (i,j)
                    z = p[i,j]
                    (z.hi-z.lo)/2
                end
                report(method,bits,join(shape,"x"),radii)
            end
        end
        for k in (1,4,16,64)
            radii = [block_radius(view(A,i,:),view(B,:,j),k) for (i,j) in coords]
            report("block_l1_linf",0,string(k),radii)
        end
    end
end

if abspath(PROGRAM_FILE) == @__FILE__
    compare_centers()
end
