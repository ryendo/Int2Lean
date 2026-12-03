function norm_caps!(b,x,lines,data,hyp)
    m,n=b.nodes[x].m,b.nodes[x].n
    ax,ha=mapblocks!(b,:abs,x)
    push!(lines,"have habs : Encloses b$ax (absEntries $data) := fun i j => $ha i j _ ($hyp i j)")
    rows,hr=productproof!(b,ax,leaf!(b,n,1,Bounds(1,1)))
    cols,hc=productproof!(b,leaf!(b,1,m,Bounds(1,1)),ax)
    r=extrema_witness(b,rows)[2]; c=extrema_witness(b,cols)[2]
    _,ir=inclusion!(b,rows,leaf!(b,m,1,Bounds(0,r)))
    _,ic=inclusion!(b,cols,leaf!(b,1,n,Bounds(0,c)))
    push!(lines,"have hr := $ir _ ($hr _ (ones : Reals $n 1) habs ones_mem)",
        "have hc := $ic _ ($hc (ones : Reals 1 $m) _ ones_mem habs)",
        "rw [row_sums] at hr","rw [col_sums] at hc")
    r,c
end
function spectral_norm_proof(A,supplied;name="opnorm",vector=nothing)
    checked_name(name)
    m,n=size(A); min(m,n)>0 || throw(DimensionMismatch("expected nonempty matrix"))
    s=asbounds(supplied)
    if vector===nothing && A isa Union{Diagonal,SparseMatrixCSC}
        direct=band_norm(A,s,name)
        isnothing(direct) || return direct
    end
    b=QuadBuilder(); x=model!(b,A); va=last(validproof!(b,x))
    lines=String[]; extra=""
    r,c=norm_caps!(b,x,lines,"A.val","A.property")
    if s.lo>0
        sq,h=mapblocks!(b,:square,x)
        cols,hc=productproof!(b,leaf!(b,1,m,Bounds(1,1)),sq)
        _,_,_,_,j=extrema_witness(b,cols)
        loc=QuadMatrix(b.nodes,cols)[1,j]
        push!(lines,"have hs : Encloses b$sq (sqEntries A.val) := fun i j => $h i j _ (A.property i j)",
            "have hcol := $hc (ones : Reals 1 $m) _ ones_mem hs","rw [col_sums] at hcol")
        lower="column_lower A.val $(j-1) (s:=$(lit(loc))) (hcol 0 $(j-1)) (by decide +kernel)"
        if loc.lo<s.lo^2 && (vector!==nothing || max(m,n)<=64)
            # A rounded singular vector only proposes a direction. All inequalities are rational.
            v=if vector===nothing
                M=[Float64(midpoint(QuadMatrix(b.nodes,x)[i,k])) for i in 1:m,k in 1:n]
                all(isfinite,M) || throw(ProofWitnessUnavailable("provide a rational lower-bound vector for this magnitude"))
                round.(BigInt,svd(M).V[:,1].*2^24)
            else
                length(vector)==n || throw(DimensionMismatch("lower-bound vector length"))
                vector
            end
            v=Q.(v); q=sum(abs2,v)
            q>0 || throw(ArgumentError("lower-bound vector must be nonzero"))
            w=model!(b,column(v)); y,hy=productproof!(b,x,w)
            yy,hs=mapblocks!(b,:square,y)
            total,hz=productproof!(b,leaf!(b,1,m,Bounds(1,1)),yy)
            score=QuadMatrix(b.nodes,total)[1,1]
            extra*="private def direction : Fin $n → ℚ := $(vec(rat.(v)))\n"
            push!(lines,"have hw := point_vector b$w direction (by decide +kernel)",
                "have hy := $hy _ _ A.property hw",
                "have hsq : Encloses b$yy (sqEntries _) := fun i j => $hs i j _ (hy i j)",
                "have hz := $hz (ones : Reals 1 $m) _ ones_mem hsq",
                "rw [col_sums] at hz")
            lower="vector_lower A.val (fun i => (direction i:ℝ)) (s:=$(lit(score))) (q:=$(rat(q))) (by decide +kernel) (point_norm direction _ (by decide +kernel)) (hz 0 0) (by decide +kernel)"
        end
    else
        lower="spectral_nonneg A.val (lo:=$(rat(s.lo))) (by decide +kernel)"
    end
    upper="schur_upper A.val $(rat(r)) $(rat(c)) $(rat(s.hi)) (fun i => (hr i 0).2) (fun j => (hc 0 j).2) (by decide +kernel)"
    if r*c>s.hi^2 && s.hi>=0
        # Orthogonal and nearly orthogonal columns benefit from their Gram matrix.
        xt,ht=transposeblocks!(b,x)
        g,hg=productproof!(b,xt,x)
        gramlines=String[]
        rg,cg=norm_caps!(b,g,gramlines,"G","hg")
        push!(lines,"have upper : spectralNorm A.val ≤ output.hi := by",
            "  let G := A.val.transpose * A.val",
            "  have hg : Encloses b$g G := $hg _ _ ($ht ▸ transpose_mem A.property) A.property")
        if rg*cg>s.hi^4 && n<=64
            I=model!(b,Diagonal(fill(s.hi^2,n)))
            H,hH=entryproof!(b,:sub,I,g)
            extra*=ldl_data(QuadMatrix(b.nodes,H))
            push!(lines,"  have hi := shift_mem b$I $(rat(s.hi)) (by decide +kernel)",
                "  have hh : Encloses b$H (((($(rat(s.hi)):ℚ):ℝ)^2) • (1 : Reals $n $n) - G) := fun i j => $hH i j _ _ (hi i j) (hg i j)",
                "  exact spectral_of_psd A.val _ (by decide +kernel) (ldl_psd factor pivots (by decide +kernel) hh (shiftedGramHermitian A.val _))")
        else
            append!(lines,["  "*l for l in gramlines])
            push!(lines,"  exact gram_upper A.val $(rat(s.hi)) $(rat(s.hi^2)) (by decide +kernel) (schur_upper G $(rat(rg)) $(rat(cg)) $(rat(s.hi^2)) (fun i => (hr i 0).2) (fun j => (hc 0 j).2) (by decide +kernel))")
        end
        upper="upper"
    end
    push!(lines,"exact ⟨$lower,$upper⟩")
    io=IOBuffer()
    quad_preamble(io,b,name,isempty(extra) ? "OperatorNorm" : "Positivity";extra)
    println(io,"def inputA := b$x\ndef output : Box := $(lit(s))\ntheorem inputA_valid : Valid inputA := $va")
    println(io,"open scoped Matrix.Norms.L2Operator\ntheorem result (A : Family inputA) : output.Holds ‖A.val‖ := by")
    foreach(l->println(io,"  ",l),lines)
    finish_artifact(io,:opnorm2,s,name)
end
