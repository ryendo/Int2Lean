import Intval2Lean.Elementary
import Mathlib.Analysis.Complex.Norm

namespace Intval2Lean

structure Rectangle where
  re : Box
  im : Box

def Rectangle.Holds (r : Rectangle) (z : ℂ) : Prop := r.re.Holds z.re ∧ r.im.Holds z.im

theorem abs_complex {s : Box} {z : ℂ} (h : s.Holds (Real.sqrt (z.re^2 + z.im^2))) : s.Holds ‖z‖ := by
  simpa [Complex.norm_def,Complex.normSq_apply,pow_two] using h

end Intval2Lean
