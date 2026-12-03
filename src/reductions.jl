const REDUCTIONS = (:sum,:mean,:trace,:minimum,:maximum,:norm1,:norm2,:norminf,:opnorm1,:opnorminf,:opnorm2)

# A maximum needs an upper bound on every entry and a lower bound at one location.
# Compute both from the block DAG, retaining a concrete maximizing coordinate.
function extrema_witness(b,root)
    cache=Dict{Int,Tuple{Q,Q,Q,Int,Int}}()
    function visit(id)
        get!(cache,id) do
            t=b.nodes[id]
            t.value!==nothing && return (t.value.lo,t.value.hi,t.value.lo,1,1)
            u,w=t.m÷2,t.n÷2
            candidates=[(visit(c),k) for (k,c) in enumerate(t.children) if min(b.nodes[c].m,b.nodes[c].n)>0]
            (best,k)=argmax(z->z[1][3],candidates)
            (minimum(z->z[1][1],candidates),maximum(z->z[1][2],candidates),best[3],
             best[4]+(k>2 ? u : 0),best[5]+(iseven(k) ? w : 0))
        end
    end
    visit(root)
end
function traceproof!(b,x)
    cache=Dict{Int,Tuple{Bounds,String}}()
    function visit(id)
        get!(cache,id) do
            t=b.nodes[id]
            if t.value!==nothing
                a=t.value
                s=Bounds(t.n*a.lo,t.n*a.hi)
                body="trace_fill $(t.n) $(lit(a)) $(lit(s)) (by decide +kernel)"
            else
                a,ha=visit(t.children[1]); d,hd=visit(t.children[4])
                s=Bounds(a.lo+d.lo,a.hi+d.hi)
                body="trace_join $ha $hd (by decide +kernel)"
            end
            s,proof!(b,"TraceCert b$id $(lit(s))",body)
        end
    end
    visit(x)
end
# A direct additive fold over the original blocks. Julia supplies the range of
# each distinct block, before Lean checks the leaf and four-child inequalities.
function totalproof!(b,root,op)
    f=op===:norm2 ? unary_function(:square,nothing) : op===:norm1 ? "abs" : "id"
    cache=Dict{Int,Tuple{Bounds,String}}()
    function visit(id)
        get!(cache,id) do
            t=b.nodes[id]
            if t.value!==nothing
                a=t.value
                if op in (:norm1,:norm2)
                    fn=op===:norm2 ? :square : :abs
                    v=prepared_image(fn,a)
                    scalar="(fun _ hx => "*unary_step(fn,a,v,"hx",nothing,0)*")"
                else
                    v=a
                    scalar="(fun _ hx => hx)"
                end
                count=big(t.m)*t.n
                s=Bounds(count*v.lo,count*v.hi)
                body="total_fill $(lit(a)) $(lit(v)) $(lit(s)) $scalar (by decide +kernel)"
            else
                ch=map(visit,t.children)
                s=Bounds(sum(x->x[1].lo,ch),sum(x->x[1].hi,ch))
                body="total_join "*join(last.(ch)," ")*" (by decide +kernel)"
            end
            s,proof!(b,"TotalCert $f b$id $(lit(s))",body)
        end
    end
    visit(root)
end

function reduction_proof(op::Symbol,A::AbstractMatrix,answer;name=string(op))
    checked_name(name)
    op in REDUCTIONS || throw(ArgumentError("unknown reduction $op"))
    m,n=size(A)
    min(m,n)>0 || throw(DimensionMismatch("reductions require a nonempty matrix"))
    op===:trace && m!=n && throw(DimensionMismatch("trace requires a square matrix"))
    op===:opnorm2 && return spectral_norm_proof(A,answer;name)
    s=asbounds(answer)
    b=QuadBuilder()
    x=model!(b,A); va=last(validproof!(b,x))
    lines=String[]
    y=x; data="A.val"; hyp="A.property"
    transform = op in (:norminf,:opnorm1,:opnorminf) ? :abs : op===:minimum ? :neg : nothing
    if transform!==nothing
        y,h=mapblocks!(b,transform,x)
        f=unary_function(transform,nothing)
        data="(A.val.map $f)"
        push!(lines,"have hm : Encloses b$y $data := fun i j => $h i j _ (A.property i j)")
        hyp="hm"
    end
    if op===:trace
        _,h=traceproof!(b,x)
        expr="A.val.trace"
        push!(lines,"exact Box.narrow ($h _ A.property) (by decide +kernel)")
    elseif op in (:sum,:mean,:norm1,:norm2)
        totalbox,h=totalproof!(b,x,op)
        push!(lines,"have ht := $h A.val A.property")
        sumexpr="(∑ i, ∑ j, A.val i j)"
        expr=op===:norm2 ? "frobenius A.val" : op===:mean ? "$sumexpr / $(big(m)*n)" : sumexpr
        body=op===:norm2 ? "Box.root (a:=$(lit(totalbox))) ht (by decide +kernel)" :
            op===:mean ? "Box.divide (a:=$(lit(totalbox))) (b:=⟨$(big(m)*n),$(big(m)*n)⟩) ht ⟨le_rfl,le_rfl⟩ (by decide +kernel)" :
            "Box.narrow (a:=$(lit(totalbox))) ht (by decide +kernel)"
        push!(lines,"exact "*body)
    else
        if op===:opnorm1
            y,h=productproof!(b,leaf!(b,1,m,Bounds(1,1)),y)
            push!(lines,"have hc := $h (ones : Reals 1 $m) _ ones_mem $hyp","rw [col_sums] at hc")
            hyp="hc"
        elseif op===:opnorminf
            y,h=productproof!(b,y,leaf!(b,n,1,Bounds(1,1)))
            push!(lines,"have hc := $h _ (ones : Reals $n 1) $hyp ones_mem","rw [row_sums] at hc")
            hyp="hc"
        end
        lo,hi,_,i,j=extrema_witness(b,y)
        cap=leaf!(b,b.nodes[y].m,b.nodes[y].n,Bounds(lo,hi))
        _,inc=inclusion!(b,y,cap)
        pos="($(i-1) : Fin $(b.nodes[y].m)) ($(j-1) : Fin $(b.nodes[y].n))"
        target=op===:minimum ? Bounds(-s.hi,-s.lo) : s
        term="maxEntry_mem (s:=$(lit(target))) $hyp $inc $pos (by decide +kernel)"
        expr=op===:opnorm1 ? "oneNorm A.val" : op===:opnorminf ? "infinityNorm A.val" :
            op===:minimum ? "minEntry A.val" : "maxEntry $data"
        push!(lines,op===:minimum ? "exact Box.negative ($term) (by decide +kernel)" : "exact $term")
    end
    io=IOBuffer()
    scope=op===:norm2 ? "Frobenius" : op===:norminf ? "Elementwise" : op in (:opnorm1,:opnorminf) ? "Operator" : nothing
    mod=op in (:sum,:mean,:norm1,:norm2) ? "BlockSum" : scope===nothing ? "Reductions" : "Norms"
    quad_preamble(io,b,name,mod)
    println(io,"def inputA := b$x\ndef output : Box := $(lit(s))\ntheorem inputA_valid : Valid inputA := $va")
    if scope!==nothing
        println(io,"open scoped Matrix.Norms.$scope")
        expr=op===:opnorm1 ? "‖A.val.transpose‖" : "‖A.val‖"
        bridge=op===:norm2 ? "frobenius_eq_norm" : op===:norminf ? "maxAbs_eq_norm" : op===:opnorm1 ? "oneNorm_eq_norm_transpose" : "infinityNorm_eq_norm"
        pushfirst!(lines,"rw [← $bridge]")
    elseif op===:norm1
        expr="‖WithLp.toLp 1 (fun ij : Fin $m × Fin $n => A.val ij.1 ij.2)‖"
        pushfirst!(lines,"rw [← entrySum_eq_L1]")
    end
    println(io,"theorem result (A : Family inputA) : output.Holds ($expr) := by")
    foreach(l->println(io,"  ",l),lines)
    finish_artifact(io,op,s,name)
end

# Julia's norm(A,p) flattens a matrix. opnorm(A,p) uses the induced matrix norm.
function norm_proof(A::AbstractArray,answer;p=2,name="norm")
    op = p==1 ? :norm1 : p==2 || p===:fro ? :norm2 : p==Inf ? :norminf :
        throw(ArgumentError("supported entry norms are 1, 2 (Frobenius), and Inf"))
    reduction_proof(op,A isa AbstractVector ? column(A) : A,answer;name)
end
function opnorm_proof(A::AbstractMatrix,answer;p=2,name="opnorm",vector=nothing)
    p==2 && return spectral_norm_proof(A,answer;name,vector)
    vector===nothing || throw(ArgumentError("vector is used for the induced 2-norm"))
    op = p==1 ? :opnorm1 : p==2 ? :opnorm2 : p==Inf ? :opnorminf :
        throw(ArgumentError("supported induced matrix norms are 1, 2, and Inf"))
    reduction_proof(op,A,answer;name)
end
column(v::AbstractVector) = reshape(v,:,1)
