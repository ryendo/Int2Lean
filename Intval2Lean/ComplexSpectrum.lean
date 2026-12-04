import Intval2Lean.GlobalSpectrum
import Intval2Lean.Complex
import Mathlib.Analysis.Complex.Basic

namespace Intval2Lean.Quad

theorem global_complex {n : ℕ} {p : Boxes n n} {d o : Box} {s : Rectangle} {w : ℚ}
    (cover : Included p (pattern n d o))
    (ok : o.BoundedBy w ∧ s.re.lo ≤ d.lo - (n-1:ℕ)*w ∧ d.hi + (n-1:ℕ)*w ≤ s.re.hi ∧
      s.im.lo ≤ -((n-1:ℕ):ℚ)*w ∧ ((n-1:ℕ):ℚ)*w ≤ s.im.hi)
    (A : Family p) (z : ℂ) (hz : Module.End.HasEigenvalue (A.val.map Complex.ofReal).toLin' z) :
    s.Holds z := by
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball (A:=A.val.map Complex.ofReal) hz
  have h := cover _ A.property
  have dia : d.Holds (A.val i i) := by simpa [pattern] using h i i
  have ub : ∑ j ∈ Finset.univ.erase i, ‖A.val i j‖ ≤ ((n-1:ℕ):ℝ)*w := by
    have hsum := Finset.sum_le_sum (s:=Finset.univ.erase i) (g:=fun _ => (w:ℝ))
      (f:=fun j => ‖A.val i j‖) (fun j hj => by
        have val : o.Holds (A.val i j) := by simpa [pattern,Ne.symm (Finset.mem_erase.mp hj).1] using h i j
        rw [Real.norm_eq_abs,abs_le]
        exact ⟨(by exact_mod_cast ok.1.1 : -(w:ℝ) ≤ o.lo).trans val.1,val.2.trans (by exact_mod_cast ok.1.2)⟩)
    simpa [Finset.card_erase_of_mem] using hsum
  rw [Metric.mem_closedBall,dist_eq_norm] at hi
  simp only [Matrix.map_apply,Complex.norm_real] at hi
  have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans (hi.trans ub))
  have hm := abs_le.mp ((Complex.abs_im_le_norm _).trans (hi.trans ub))
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero] at hr hm
  have lo : (s.re.lo:ℝ) ≤ (d.lo:ℝ) - ((n-1:ℕ):ℝ)*w := by exact_mod_cast ok.2.1
  have up : (d.hi:ℝ) + ((n-1:ℕ):ℝ)*w ≤ s.re.hi := by exact_mod_cast ok.2.2.1
  have il : (s.im.lo:ℝ) ≤ -((n-1:ℕ):ℝ)*w := by exact_mod_cast ok.2.2.2.1
  have iu : ((n-1:ℕ):ℝ)*w ≤ s.im.hi := by exact_mod_cast ok.2.2.2.2
  exact ⟨⟨by linarith [dia.1,hr.1],by linarith [dia.2,hr.2]⟩,⟨by linarith [hm.1],hm.2.trans iu⟩⟩

end Intval2Lean.Quad
