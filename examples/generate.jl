using IntervalArithmetic
using Intval2Lean

# These matrices and answers belong to the caller. Intval2Lean only sees the
# supplied numbers, irrespective of how the external solver obtained them.
I(lo,hi=lo) = bareinterval(Rational{BigInt},lo,hi)
a = [I(2,21//10) I(-1//10,1//10); I(-1//10,1//10) I(4,41//10)]
b = [I(1) I(2); I(3,31//10) I(1)]
product = [sum(a[i,k]*b[k,j] for k in axes(a,2)) for i in axes(a,1), j in axes(b,2)]
quotient = [I(-1//2,-3//10) I(7//10,9//10); I(23//10,51//20) I(-9//10,-13//20)]
ranges = [I(19//10,11//5), I(39//10,21//5)]
separate_roots = [I(199//100,211//100), I(399//100,411//100)]
out = isempty(ARGS) ? (@__DIR__) : only(ARGS)
mkpath(out)
for (op, answer) in ((:add,a+b),(:sub,a-b),(:mul,product),(:rdiv,quotient),
                    (:eigen,ranges),(:eigpair,separate_roots))
    proof = op in (:eigen,:eigpair) ? formalize(op,a;result=answer) :
                                     formalize(op,a,b;result=answer)
    write_lean(joinpath(out,string(op)*".lean"),proof)
end
