# Compress consecutive equal coefficient pairs, then share equal subtrees in
# a balanced sum of their two endpoint counts. Input order is preserved.
function diagonal_indexed(A,k,s,B,name;edges=nothing)
    n=size(A,1)
    ordinary=isnothing(B)
    ordinary || size(B)==(n,n) || throw(DimensionMismatch("mass matrix shape"))
    tri=!isnothing(edges)
    cap=tri ? maximum((magnitude(asbounds(x)) for x in edges);init=zero(Q)) : zero(Q)
    radius=2*cap
    mod=tri ? "IndexedTridiagonal" : "IndexedDiagonal"
    io=IOBuffer()
    println(io,"import Intval2Lean.$mod\n\nnamespace Intval2Lean.Generated.Case_$name\nopen Intval2Lean.Indexed Intval2Lean.Indexed.Diag")
    def(io,"output","Box",lit(s))
    if tri
        println(io,"open Intval2Lean.Indexed.Tri")
        println(io,"private def cap : ℚ := $(rat(cap))")
        ty="(Intval2Lean.BandNorm.Cell cap)"
        cells=unique(asbounds.(edges))
        isempty(cells) && push!(cells,ZBOX)
        labels=Dict(c=>i for (i,c) in enumerate(cells))
        for (i,c) in enumerate(cells)
            println(io,"private def edge$i : $ty := ⟨$(lit(c)),by decide +kernel⟩")
        end
        ids=[labels[asbounds(x)] for x in edges]
        push!(ids,1) # the last row has no outgoing upper edge
        emit_selector(io,ids,ty,["edge$i" for i in eachindex(cells)],"edge")
    end
    counttype=tri ? (id->"ExpandedCount p$id (2*cap) (by decide +kernel) output") : (id->"Count p$id output")
    nodes=Dict{Tuple,Int}()
    runs=Tuple{Int,Int,Int,Int}[]
    function leaf(a,b,len)
        b.lo>0 || throw(ProofWitnessUnavailable("the mass diagonal must be strictly positive"))
        l=a.lo-radius < termwitness(point(s.lo),b).hi ? len : 0
        u=termwitness(point(s.hi),b).lo < a.hi+radius ? len : 0
        id=get!(nodes,(:fill,len,a,b)) do
            id=length(nodes)+1
            println(io,"private def c$id : Entry $ordinary := ⟨$(lit(a)),$(lit(b)),by decide +kernel⟩")
            println(io,"private def p$id : Data $ordinary $len := fun _ => c$id")
            c=tri ? "(expand c$id (2*cap) (by decide +kernel))" : "c$id"
            println(io,"private theorem h$id : $(counttype(id)) $l $u := count_fill $c output $l $u (by decide +kernel)")
            id
        end
        (id,len,l,u)
    end
    function branch(first,last)
        first==last && return runs[first]
        mid=first+(last-first)÷2
        x,m,l,u=branch(first,mid)
        y,width,r,v=branch(mid+1,last)
        id=get!(nodes,(:join,x,y)) do
            id=length(nodes)+1
            println(io,"private def p$id := Intval2Lean.Indexed.Diag.join p$x p$y")
            joinlemma=tri ? "join_count" : "count_join"
            println(io,"private theorem h$id : $(counttype(id)) $(l+r) $(u+v) := $joinlemma h$x h$y")
            id
        end
        (id,m+width,l+r,u+v)
    end
    entry(i)=(asbounds(A.diag[i]),ordinary ? Bounds(1,1) : asbounds(B.diag[i]))
    start=1
    prev=entry(1)
    for i in 2:n
        next=entry(i)
        if next!=prev
            push!(runs,leaf(prev...,i-start))
            start=i; prev=next
        end
    end
    push!(runs,leaf(prev...,n-start+1))
    root,_,lowcount,highcount=branch(1,length(runs))
    lowcount<k && highcount<=n-k || throw(ProofWitnessUnavailable("the structured endpoint counts do not certify index $k"))
    if tri
        println(io,"def inputA := Tri.boxes p$root edge\ntheorem inputA_inhabited : Nonempty (SymmetricFamily inputA) := Tri.inhabited p$root edge")
    else
        println(io,"def inputA := boxesA p$root\ntheorem inputA_valid : Valid inputA := validA p$root")
    end
    println(io,"def inputB := boxesB p$root\ntheorem inputB_valid : Valid inputB := validB p$root")
    family=tri ? "SymmetricFamily" : "Family"
    checker=tri ? "Tri.enclosed edge (by decide +kernel)" : "Diag.enclosed p$root"
    idx="(⟨$(k-1),by decide⟩ : Fin $n)"
    if ordinary
        println(io,"theorem result (A : $family inputA) : RankedEigenvalue A.val 1 $idx output :=")
        println(io,"  ($checker output $idx h$root (by decide +kernel) A (oneMember p$root)).2")
    else
        println(io,"theorem result (A : $family inputA) (B : Family inputB) : B.val.PosDef ∧ RankedEigenvalue A.val B.val $idx output :=")
        println(io,"  $checker output $idx h$root (by decide +kernel) A B")
    end
    finish_artifact(io,:eigenindex,s,name)
end
