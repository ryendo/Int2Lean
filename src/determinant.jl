negbox(a)=Bounds(-a.hi,-a.lo)
subbox(a,b)=Bounds(a.lo-b.hi,a.hi-b.lo)
function laplace_witness(A)
    n=size(A,1)
    n==0 && return Bounds(1,1)
    s=ZBOX
    for j in 1:n
        iszero(A[1,j]) && continue
        t=termwitness(A[1,j],laplace_witness(A[2:end,[k for k in 1:n if k!=j]]))
        s=isodd(j) ? Bounds(s.lo+t.lo,s.hi+t.hi) : subbox(s,t)
    end
    s
end

# A dense pivot step serializes only the changed row, its multiplier and its term bounds.
# The leading exact zero follows from cancellation in the real row operation.
function dense_det!(b,x;laplace=false)
    M=Matrix(QuadMatrix(b.nodes,x))
    n=size(M,1); p=node(x); steps=Tuple{Symbol,String}[]
    function decl(ty,val)
        id="d"*string(length(b.proofs)+1)
        push!(b.proofs,"private def $id : $ty := $val")
        id
    end
    function cofactor()
        r=laplace_witness(M)
        h=proof!(b,"DetCert $p $(lit(r))","fun A h => Box.narrow (laplace_mem $p A h) (by decide +kernel)")
        r,h
    end
    function backward(r,h)
        for (op,body) in Iterators.reverse(steps)
            if op===:swap
                r=negbox(r); body*=" $h (by decide +kernel)"
            else
                body*=" $h"
            end
            start=split(body)[2]
            h=proof!(b,"DetCert $start $(lit(r))",body)
        end
        r,h
    end
    laplace && return cofactor()
    for k in 1:n-1
        all(i->iszero(M[i,k]),k+1:n) && continue
        candidates=filter(i->!(M[i,k].lo<=0<=M[i,k].hi),k:n)
        if isempty(candidates)
            n<=6 && return backward(cofactor()...)
            throw(ProofWitnessUnavailable("no pivot excludes zero in column $k; use method=:laplace for a small block or subdivide the input"))
        end
        pivot=argmax(i->max(M[i,k].lo,-M[i,k].hi),candidates)
        if pivot!=k
            M[[k,pivot],:]=M[[pivot,k],:]
            push!(steps,(:swap,"det_swap $p $(k-1) $(pivot-1) (by decide +kernel)"))
            p=decl("Boxes $n $n","$p.submatrix (Equiv.swap $(k-1) $(pivot-1)) id")
        end
        d=M[k,k]
        for i in k+1:n
            iszero(M[i,k]) && continue
            c=termwitness(M[i,k],Bounds(inv(d.hi),inv(d.lo)))
            terms=[termwitness(c,v) for v in M[k,:]]
            new=subbox.(M[i,:],terms); new[k]=ZBOX
            t=decl("Fin $n → Box",vec(lit.(terms)))
            row=decl("Fin $n → Box",vec(lit.(new)))
            push!(steps,(:elim,"det_elim $p $(k-1) $(i-1) $(lit(c)) $t $row (by decide +kernel)"))
            p=decl("Boxes $n $n","$p.updateRow $(i-1) $row")
            M[i,:]=new
        end
    end
    r=foldl(termwitness,(M[i,i] for i in 1:n);init=Bounds(1,1))
    lastproof=proof!(b,"DetCert $p $(lit(r))","upper_finish $p $(lit(r)) (by decide +kernel) (by decide +kernel)")
    backward(r,lastproof)
end

"""Certify determinants using shared triangular blocks and pivoted interval elimination.
Select method=:laplace to explicitly use division-free cofactor expansion within dense blocks."""
function determinant_proof(A::AbstractMatrix,answer;name="determinant",method=:auto)
    checked_name(name)
    n=size(A,1); size(A,2)==n && n>0 || throw(DimensionMismatch("determinants require a nonempty square matrix"))
    method in (:auto,:laplace) || throw(ArgumentError("expected :auto or :laplace"))
    s=asbounds(answer); b=QuadBuilder(); x=model!(b,A)
    cache=Dict{Int,Tuple{Bounds,String}}()
    function visit(id)
        get!(cache,id) do
            t=b.nodes[id]
            if t.n==1
                r=QuadMatrix(b.nodes,id)[1,1]
                return r,proof!(b,"DetCert b$id $(lit(r))","det_one")
            end
            if t.value!==nothing && t.value.lo==t.value.hi
                return ZBOX,proof!(b,"DetCert b$id zeroBox","det_constant $(t.n) $(lit(t.value)) (by decide +kernel)")
            end
            if t.value===nothing
                a,e,c,d=t.children
                upper=b.nodes[c].value==ZBOX
                if upper || b.nodes[e].value==ZBOX
                    l,hl=visit(a); r,hr=visit(d); out=termwitness(l,r)
                    lemma=upper ? "det_upper" : "det_lower"
                    return out,proof!(b,"DetCert b$id $(lit(out))","$lemma $hl $hr (by decide +kernel)")
                end
            end
            dense_det!(b,id;laplace=method===:laplace)
        end
    end
    r,h=visit(x); _,va=validproof!(b,x)
    io=IOBuffer(); quad_preamble(io,b,name,"Determinant")
    println(io,"def inputA := b$x\ndef output : Box := $(lit(s))\ntheorem inputA_valid : Valid inputA := $va")
    println(io,"theorem result (A : Family inputA) : output.Holds A.val.det := Box.narrow (a:=$(lit(r))) ($h _ A.property) (by decide +kernel)")
    finish_artifact(io,:det,s,name)
end
