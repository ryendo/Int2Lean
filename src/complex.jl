"""A rectangular complex interval with independent closed real and imaginary components."""
struct ComplexBox
    re::Bounds
    im::Bounds
    ComplexBox(re,im)=new(asbounds(re),asbounds(im))
end
complexbox(z::ComplexBox)=z
complexbox(z::Complex)=ComplexBox(real(z),imag(z))
complexbox(z)=ComplexBox(z,0)
lit(z::ComplexBox)="⟨$(lit(z.re)), $(lit(z.im))⟩"

"""Certify complex rectangular add/subtract/multiply/divide, conjugation, magnitude, or squared magnitude."""
function complex_proof(op::Symbol,x,others...;result,name="complex")
    checked_name(name)
    binary=op in (:add,:sub,:mul,:divide,:div)
    binary || op in (:conj,:abs,:abs2,:neg) || throw(ArgumentError("unknown complex operation $op"))
    length(others)==Int(binary) || throw(ArgumentError("wrong complex operation arity"))
    a=complexbox(x); scalar=op in (:abs,:abs2); s=scalar ? asbounds(result) : complexbox(result)
    io=IOBuffer()
    println(io,"import Intval2Lean.Complex\n\nnamespace Intval2Lean.Generated.Case_$name\ndef inputA : Rectangle := $(lit(a))")
    if binary
        b=complexbox(only(others));println(io,"def inputB : Rectangle := $(lit(b))")
    end
    println(io,"def output : ",scalar ? "Box" : "Rectangle"," := ",lit(s))
    expr=Dict(:add=>"z+w",:sub=>"z-w",:mul=>"z*w",:divide=>"z/w",:div=>"z/w",:conj=>"star z",:neg=>"-z",:abs=>"‖z‖",:abs2=>"Complex.normSq z")[op]
    println(io,"theorem result ",binary ? "(z w : ℂ) (hz : inputA.Holds z) (hw : inputB.Holds w)" : "(z : ℂ) (hz : inputA.Holds z)",
        " : output.Holds ($expr) := by")
    counter=0
    function step(f,l,r=nothing;out=nothing)
        v,h=l
        if r===nothing
            t=isnothing(out) ? prepared_image(f,v) : out
            body=unary_step(f,v,t,h,nothing,12)
        else
            y,g=r
            t=if !isnothing(out)
                out
            elseif f===:hadamard
                termwitness(v,y)
            elseif f===:add
                Bounds(v.lo+y.lo,v.hi+y.hi)
            else
                subbox(v,y)
            end
            body=binary_step(f,v,y,t,h,g)
        end
        counter+=1; id="h$counter"
        println(io,"  have $id := $body")
        t,id
    end
    ar,ai=(a.re,"hz.1"),(a.im,"hz.2")
    if binary
        br,bi=(b.re,"hw.1"),(b.im,"hw.2")
    end
    if op in (:add,:sub)
        _,r=step(op,ar,br;out=s.re); _,i=step(op,ai,bi;out=s.im)
    elseif op===:conj
        r="Box.narrow hz.1 (by decide +kernel)"; _,i=step(:neg,ai;out=s.im)
    elseif op===:neg
        _,r=step(:neg,ar;out=s.re); _,i=step(:neg,ai;out=s.im)
    elseif op===:mul
        _,r=step(:sub,step(:hadamard,ar,br),step(:hadamard,ai,bi);out=s.re)
        _,i=step(:add,step(:hadamard,ar,bi),step(:hadamard,ai,br);out=s.im)
    elseif op in (:divide,:div)
        d=step(:add,step(:square,br),step(:square,bi))
        re=step(:add,step(:hadamard,ar,br),step(:hadamard,ai,bi))
        im=step(:sub,step(:hadamard,ai,br),step(:hadamard,ar,bi))
        _,r=step(:divide,re,d;out=s.re); _,i=step(:divide,im,d;out=s.im)
        println(io,"  constructor\n  · simpa only [output,Complex.div_re, Complex.normSq_apply, pow_two, add_div] using $r")
        println(io,"  · simpa only [output,Complex.div_im, Complex.normSq_apply, pow_two, sub_div] using $i")
    else
        d=step(:add,step(:square,ar),step(:square,ai);out=op===:abs2 ? s : nothing)
        if op===:abs2
            println(io,"  simpa only [output,Complex.normSq_apply,pow_two] using ",d[2])
        else
            _,h=step(:sqrt,d;out=s);println(io,"  exact abs_complex $h")
        end
    end
    if op in (:add,:sub,:mul,:conj,:neg)
        println(io,"  exact ⟨$r,$i⟩")
    end
    finish_artifact(io,op,s,name)
end
