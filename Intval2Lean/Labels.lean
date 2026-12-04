import Intval2Lean.Matrix

namespace Intval2Lean

/-- Zero-based, fixed-width hexadecimal tags. The bytes are literal theorem data. -/
def labelAt (text : String) (width index : Nat) : Nat :=
  (List.range width).foldl (fun acc j =>
    let byte := (text.toUTF8[index*width+j]?.getD 48).toNat
    acc * 16 + (if byte ≤ 57 then byte-48 else byte-87)) 0

end Intval2Lean
