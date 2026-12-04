# Store the original entries by column-minus-row offset. A differing coefficient
# or a hole on a band is represented explicitly in the row selector.
function band_norm(A,s,name)
    m,n=size(A)
    bands=Dict{Int,Vector{Tuple{Int,Bounds}}}()
    position=(1,1); best=zero(Q)
    for (i,row) in enumerate(sparse_rows(A)), (j,x) in row
        iszero(x) && continue
        v=get!(()->Tuple{Int,Bounds}[],bands,j-i)
        push!(v,(i,x))
        length(bands)>32 && return nothing
        low=max(-x.hi,x.lo)
        if low>best
            best=low; position=(i,j)
        end
    end
    s.lo<=best || return nothing
    caps=Dict(d=>maximum(e->magnitude(e[2]),entries) for (d,entries) in bands)
    sum(values(caps);init=zero(Q))<=s.hi || return nothing
    io=IOBuffer()
    println(io,"import Intval2Lean.BandNorm\n\nnamespace Intval2Lean.Generated.Case_$name\nopen Intval2Lean.BandNorm")
    terms=String[]
    for (k,d) in enumerate(sort!(collect(keys(bands))))
        entries=bands[d]; cap=caps[d]; firstbox=first(entries)[2]
        # Positions outside the matrix do not contribute to this diagonal.
        count=max(0,min(m,n-d)-max(1,1-d)+1)
        println(io,"namespace B$k")
        ty="Cell $(rat(cap))"
        if length(entries)==count && all(e->e[2]==firstbox,entries)
            println(io,"def pick (_ : Fin $m) : $ty := ⟨$(lit(firstbox)),by decide +kernel⟩")
        else
            ids=ones(Int,m); boxes=Bounds[ZBOX]; labels=Dict(ZBOX=>1)
            for (i,v) in entries
                ids[i]=get!(labels,v) do
                    push!(boxes,v); length(boxes)
                end
            end
            table=String[]
            for (j,v) in enumerate(boxes)
                println(io,"private def c$j : $ty := ⟨$(lit(v)),by decide +kernel⟩")
                push!(table,"c$j")
            end
            emit_selector(io,ids,"($ty)",table,"pick")
        end
        println(io,"end B$k")
        push!(terms,"⟨$(rat(Q(d))),$(rat(cap)),by decide +kernel,B$k.pick⟩")
    end
    println(io,"def bands : List (Band $m) := [",join(terms,","),"]\ndef inputA := model $n bands\ndef output : Box := $(lit(s))")
    println(io,"theorem inputA_valid : Valid inputA := valid bands\nopen scoped Matrix.Norms.L2Operator")
    println(io,"theorem result (A : Family inputA) : output.Holds ‖A.val‖ :=")
    println(io,"  enclosed bands output $(position[1]-1) $(position[2]-1) (by decide +kernel) A")
    finish_artifact(io,:opnorm2,s,name)
end
