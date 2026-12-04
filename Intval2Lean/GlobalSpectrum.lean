import Intval2Lean.Quad
import Intval2Lean.Range

namespace Intval2Lean.Quad

def pattern (n : ℕ) (d o : Box) : Boxes n n := fun i j => if i=j then d else o

theorem pattern_one (d o : Box) : (fill d : Boxes 1 1) = pattern 1 d o := by
  funext i j
  simp [pattern,fill,Subsingleton.elim i j]

theorem pattern_join {u v} (d o : Box) {a : Boxes u u} {b : Boxes v v}
    (ha : a = pattern u d o) (hb : b = pattern v d o) :
    join a (fill o) (fill o) b = pattern (u+v) d o := by
  subst a; subst b
  funext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp only [join,pattern,Matrix.submatrix_apply,
    Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq] <;> simp [Matrix.fromBlocks,pattern,fill]

theorem global_spectrum {n : ℕ} {p : Boxes n n} {d o s : Box} {w : ℚ}
    (cover : Included p (pattern n d o))
    (checked : o.BoundedBy w ∧ s.lo ≤ d.lo - (n-1:ℕ)*w ∧ d.hi + (n-1:ℕ)*w ≤ s.hi)
    (A : Family p) (t : ℝ) (ht : Module.End.HasEigenvalue A.val.toLin' t) : s.Holds t := by
  have h := cover _ A.property
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball ht
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hi
  have diag : d.Holds (A.val i i) := by simpa [pattern] using h i i
  have ub : ∑ j ∈ Finset.univ.erase i, ‖A.val i j‖ ≤ ((n-1:ℕ):ℝ)*w := by
    have hsum := Finset.sum_le_sum (s:=Finset.univ.erase i) (g:=fun _ => (w:ℝ))
      (f:=fun j => ‖A.val i j‖) (fun j hj => by
        have z : o.Holds (A.val i j) := by simpa [pattern,Ne.symm (Finset.mem_erase.mp hj).1] using h i j
        rw [Real.norm_eq_abs,abs_le]
        exact ⟨(by exact_mod_cast checked.1.1 : -(w:ℝ) ≤ o.lo).trans z.1,z.2.trans (by exact_mod_cast checked.1.2)⟩)
    simpa [Finset.card_erase_of_mem] using hsum
  have hl : (s.lo:ℝ) ≤ (d.lo:ℝ) - ((n-1:ℕ):ℝ)*w := by exact_mod_cast checked.2.1
  have hu : (d.hi:ℝ) + ((n-1:ℕ):ℝ)*w ≤ (s.hi:ℝ) := by exact_mod_cast checked.2.2
  constructor <;> linarith [diag.1,diag.2,hi.1,hi.2]

end Intval2Lean.Quad
