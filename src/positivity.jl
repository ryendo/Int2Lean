# Lower bound in the order of symmetric matrices. Every symmetric member minus
# this center has a weakly diagonally dominant residual with nonnegative diagonal.
function lower_symmetric_center(P)
    n=size(P,1)
    C=[(midpoint(P[i,j])+midpoint(P[j,i]))/2 for i in 1:n,j in 1:n]
    for i in 1:n
        C[i,i]=P[i,i].lo-sum((max(abs(P[i,j].lo-C[i,j]),abs(P[i,j].hi-C[i,j]))
                               for j in 1:n if j!=i);init=zero(Q))
    end
    C
end

# Remove a symmetric rational center whose remaining interval error is diagonally
# dominant, then factor the center. Lean checks both properties independently.
function ldl_factors(P)
    n=size(P,1)
    S=lower_symmetric_center(P)
    T=zeros(Q,n,n); d=zeros(Q,n)
    for k in 1:n
        d[k]=S[k,k]; T[k,k]=1
        d[k]<0 && throw(ProofWitnessUnavailable("negative LDL pivot at $k"))
        if iszero(d[k])
            all(iszero,view(S,k,k+1:n)) || throw(ProofWitnessUnavailable("incompatible zero LDL pivot at $k"))
            continue
        end
        for j in k+1:n
            T[k,j]=S[k,j]/d[k]
        end
        for j in k+1:n,i in k+1:j
            S[i,j]-=T[k,i]*d[k]*T[k,j]
        end
    end
    T,d
end
function ldl_data(P)
    T,d=ldl_factors(P); n=length(d)
    "private def factor : Rats $n $n := $(matrixlit(T))\nprivate def pivots : Fin $n → ℚ := $(vec(rat.(d)))\n"
end

"""Certify positive semidefiniteness for every symmetric member of the input family."""
function psd_proof(A::AbstractMatrix;name="positiveSemidefinite")
    positivity_proof(A,name,nothing)
end

"""Prove Mathlib positive definiteness for all symmetric members using a positive rational margin."""
function pd_proof(A::AbstractMatrix; margin, name="positiveDefinite")
    q=Q(margin)
    q>0 || throw(ArgumentError("positive definiteness requires a strictly positive margin"))
    positivity_proof(A,name,q)
end

function diagonal_positivity(values,name,margin)
    q = isnothing(margin) ? zero(Q) : margin
    boxes = asbounds.(values)
    table = unique(boxes)
    all(a -> q <= a.lo, table) || throw(ProofWitnessUnavailable("a diagonal interval is below the requested margin"))
    ids = Dict(a=>i for (i,a) in enumerate(table))
    io = IOBuffer()
    println(io,"import Intval2Lean.Dominance\n\nnamespace Intval2Lean.Generated.Case_$name\nopen Intval2Lean.Quad")
    ty = "(DiagonalBound $(rat(q)))"
    for (i,a) in enumerate(table)
        println(io,"private def cell$i : $ty := ⟨$(lit(a)),by decide +kernel,by decide +kernel⟩")
    end
    emit_selector(io,[ids[a] for a in boxes],ty,["cell$i" for i in eachindex(table)],"entries")
    println(io,"def inputA := diagonalInput entries\ntheorem inputA_valid : Valid inputA := diagonalValid entries")
    kind = isnothing(margin) ? "PosSemidef" : "PosDef"
    lemma = isnothing(margin) ? "diagonal_psd entries" : "diagonal_pd entries (by decide +kernel)"
    println(io,"theorem result (A : Family inputA) (symm : A.val.IsHermitian) : A.val.$kind := $lemma A symm")
    finish_artifact(io,isnothing(margin) ? :psd : :pd,true,name)
end

function positivity_proof(A,name,margin)
    checked_name(name)
    n=size(A,1); size(A,2)==n && n>0 || throw(DimensionMismatch("expected a nonempty square matrix"))
    A isa Diagonal && return diagonal_positivity(A.diag,name,margin)
    P=boxmatrix(A)
    for j in 1:n,i in 1:j-1
        max(P[i,j].lo,P[j,i].lo)<=min(P[i,j].hi,P[j,i].hi) ||
            throw(ArgumentError("input admits no symmetric member"))
    end
    b=QuadBuilder(); x=model!(b,P); _,v=validproof!(b,x)
    shifted=copy(P)
    if !isnothing(margin)
        for i in 1:n
            shifted[i,i]=subbox(P[i,i],point(margin))
        end
    end
    dominant = all(1:n) do i
        sum((magnitude(shifted[i,j]) for j in 1:n if j != i); init=zero(Q)) <= shifted[i,i].lo
    end
    io=IOBuffer()
    quad_preamble(io,b,name,dominant ? "Dominance" : "Positivity"; extra=dominant ? "" : ldl_data(shifted))
    println(io,"def inputA := b$x\ntheorem inputA_valid : Valid inputA := $v")
    if isnothing(margin)
        println(io,"theorem result (A : Family inputA) (symm : A.val.IsHermitian) : A.val.PosSemidef :=")
        lemma = dominant ? "dominant_psd" : "ldl_psd factor pivots"
        println(io,"  $lemma (p:=inputA) (by decide +kernel) A.property symm")
    else
        println(io,"theorem result (A : Family inputA) (symm : A.val.IsHermitian) : A.val.PosDef :=")
        lemma = dominant ? "dominant_pd" : "pd_of_margin"
        factors = dominant ? "" : " factor pivots"
        println(io,"  $lemma $(rat(margin)) (by decide +kernel)$factors (p:=inputA) (by decide +kernel) A.property symm")
    end
    finish_artifact(io,isnothing(margin) ? :psd : :pd,true,name)
end
