const BOX_MEASURES=Dict(:inf=>"lo",:sup=>"hi",:mid=>"midpoint",:rad=>"radius",
                        :diam=>"diameter",:mag=>"mag",:mig=>"mig")
const BOX_RELATIONS=(:subset,:interior,:disjoint,:overlap,:contains)

"""Check interval endpoints, midpoint/radius, magnitude/mignitude, set operations, and relations.
Use `nothing` as the submitted result for an empty intersection."""
function box_proof(op::Symbol,x,others...;result,name=string(op))
    op=get(BOX_ALIASES,op,op)
    checked_name(name)
    a=asbounds(x); io=IOBuffer()
    println(io,"import Intval2Lean.Geometry\n\nnamespace Intval2Lean.Generated.Case_$name\ndef inputA : Box := $(lit(a))")
    unary=haskey(BOX_MEASURES,op) || op===:bisect
    length(others)==Int(!unary) || throw(ArgumentError("incorrect number of interval arguments"))
    if !unary
        b=asbounds(only(others))
        println(io,"def inputB : Box := $(lit(b))")
    end
    if op===:bisect
        length(result)==2 || throw(ArgumentError("bisect requires two output intervals"))
        s=asbounds.(collect(result))
        println(io,"def left : Box := $(lit(s[1]))\ndef right : Box := $(lit(s[2]))")
        println(io,"theorem result : left = ⟨inputA.lo,inputA.midpoint⟩ ∧ right = ⟨inputA.midpoint,inputA.hi⟩ := by decide +kernel")
        println(io,"theorem cover (x : ℝ) : inputA.Holds x ↔ left.Holds x ∨ right.Holds x := Box.bisect_cover _ _ _ result (by decide +kernel) x")
    elseif op in (:midrad,:infsup)
        a.lo==a.hi && b.lo==b.hi || throw(ArgumentError("the constructor requires two point arguments"))
        op===:midrad && b.lo<0 && throw(DomainError(b,"radius must be nonnegative"))
        s=asbounds(result)
        endpoints=op===:infsup ? "⟨inputA.lo,inputB.lo⟩" : "⟨inputA.lo-inputB.lo,inputA.lo+inputB.lo⟩"
        println(io,"def output : Box := $(lit(s))\ntheorem result : output = $endpoints := by decide +kernel")
    elseif unary || op===:distance
        s=asbounds(result)
        f=unary ? "inputA.$(BOX_MEASURES[op])" : "inputA.distance inputB"
        println(io,"def output : Box := $(lit(s))\ntheorem result : output.Holds ($f : ℚ) := Box.holds_rat (by decide +kernel)")
    elseif op in (:intersection,:hull)
        if op===:intersection && result===nothing
            s=nothing
            println(io,"theorem result : ¬ ∃ x, inputA.Holds x ∧ inputB.Holds x := (Box.disjoint_iff _ _ (by decide +kernel) (by decide +kernel)).2 (by decide +kernel)")
        else
            s=asbounds(result)
            term=op===:hull ? "hull" : "meet"
            println(io,"def output : Box := $(lit(s))")
            println(io,"theorem result : output = inputA.$term inputB := by decide +kernel")
            if op===:intersection
                println(io,"theorem membership (x : ℝ) : output.Holds x ↔ inputA.Holds x ∧ inputB.Holds x := result ▸ Box.meet_mem _ _ _")
            else
                println(io,"theorem membership (x : ℝ) (h : inputA.Holds x ∨ inputB.Holds x) : output.Holds x := result ▸ Box.hull_mem h")
            end
        end
    elseif op in BOX_RELATIONS
        result isa Bool || throw(ArgumentError("a relation needs a Boolean result"))
        s=result
        if op===:contains
            b.lo==b.hi || throw(ArgumentError("contains requires a point as the second operand"))
            prop="inputA.ContainsRat inputB.lo"
            body="by decide +kernel"
        elseif op===:interior
            prop="inputB.lo < inputA.lo ∧ inputA.hi < inputB.hi"
            body="by decide +kernel"
        else
            overlap=op===:overlap
            subset=op===:subset
            prop=subset ? "∀ x, inputA.Holds x → inputB.Holds x" : "¬ ∃ x, inputA.Holds x ∧ inputB.Holds x"
            iff=subset ? "Box.included_iff inputA inputB (by decide +kernel)" :
                         "Box.disjoint_iff inputA inputB (by decide +kernel) (by decide +kernel)"
            want=overlap ? !s : s
            body=want ? "($iff).2 (by decide +kernel)" : "by rw [$iff]; decide +kernel"
            if overlap
                prop="∃ x, inputA.Holds x ∧ inputB.Holds x"
                s && (body="Classical.byContradiction ($body)")
            end
        end
        println(io,"theorem result : ",s ? prop : "¬ ($prop)"," := ",body)
    else
        throw(ArgumentError("unknown interval operation $op"))
    end
    finish_artifact(io,op,s,name)
end
