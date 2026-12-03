# Auxiliary evidence for an already fixed conclusion. None of these routines
# chooses or changes any caller-supplied result bound.
midpoint(x::Bounds) = (x.lo+x.hi)/2
magnitude(x::Bounds) = max(abs(x.lo),abs(x.hi))
point(x::Q) = Bounds(x,x)

function termwitness(x::Bounds, y::Bounds)
    p = (x.lo*y.lo, x.lo*y.hi, x.hi*y.lo, x.hi*y.hi)
    Bounds(extrema(p)...)
end

function terms(a,b)
    [termwitness(a[i,k],b[k,j]) for i in axes(a,1), j in axes(b,2), k in axes(a,2)]
end

function checked_terms(t, m, p, n)
    t isa AbstractArray && size(t) == (m,p,n) || throw(DimensionMismatch("dot-product witness"))
    map(asbounds,t)
end

# A right-division proof needs bounds on three intermediate products. Solvers
# can pass these native witnesses directly and skip their reconstruction.
function witness_product(a,b)
    t = terms(a,b)
    c = [Bounds(sum(x -> x.lo, t[i,j,:]),sum(x -> x.hi, t[i,j,:]))
         for i in axes(a,1), j in axes(b,2)]
    c,t
end

function division_witness(a,b,result)
    R = try
        Matrix{Q}(inv(midpoint.(b)))
    catch e
        e isa SingularException || rethrow()
        throw(ProofWitnessUnavailable("singular midpoint; no inverse witness"))
    end
    # Both the center and the admissible error come from the supplied answer.
    X = midpoint.(result)
    r = [minimum((x.hi-x.lo)/2 for x in row) for row in eachrow(result)]
    C, ct = witness_product(b,point.(R))
    ar, at = witness_product(a,point.(R))
    xc, xt = witness_product(point.(X),C)
    e = map((u,v) -> Bounds(u.lo-v.hi,u.hi-v.lo),ar,xc)
    w = magnitude.(C)
    d = minimum(C[j,j].lo - sum((w[k,j] for k in axes(b,1) if k != j); init=zero(Q))
                for j in axes(b,2))
    d > 0 || throw(ProofWitnessUnavailable("no positive preconditioned dominance margin"))
    (;R,X,C,ct,ar,at,xc,xt,e,w,d,r)
end

function detwitness(a,t)
    d1 = Bounds(t-a[1,1].hi,t-a[1,1].lo)
    d2 = Bounds(t-a[2,2].hi,t-a[2,2].lo)
    diag,off = termwitness(d1,d2),termwitness(a[1,2],a[2,1])
    (d1,d2,diag,off,Bounds(diag.lo-off.hi,diag.hi-off.lo))
end

function exact_rationals(x,dims)
    size(x) == dims || throw(DimensionMismatch("rational witness expected size $dims"))
    Q.(x)
end

function supplied_division(c,m,n)
    (; R=exact_rationals(c.R,(n,n)), X=exact_rationals(c.X,(m,n)),
       C=boxmatrix(c.C,(n,n)), ct=checked_terms(c.ct,n,n,n),
       ar=boxmatrix(c.ar,(m,n)), at=checked_terms(c.at,m,n,n),
       xc=boxmatrix(c.xc,(m,n)), xt=checked_terms(c.xt,m,n,n),
       e=boxmatrix(c.e,(m,n)), w=exact_rationals(c.w,(n,n)),
       d=Q(c.d), r=exact_rationals(c.r,(m,)))
end
