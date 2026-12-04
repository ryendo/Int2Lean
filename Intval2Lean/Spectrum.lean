import Intval2Lean.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Intval2Lean

def char2 (A : Reals 2 2) (t : ℝ) : ℝ := (t - A 0 0)*(t - A 1 1) - A 0 1*A 1 0

private theorem eigen_iff (A : Reals 2 2) (t : ℝ) :
    Module.End.HasEigenvalue A.toLin' t ↔ char2 A t = 0 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', Matrix.charpoly_fin_two]
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Matrix.trace_fin_two, Matrix.det_fin_two]
  unfold char2
  constructor <;> intro h <;> linarith

structure DetWitness where
  a : Box
  d : Box
  diag : Box
  offDiag : Box
  det : Box

abbrev DetOK (P : Boxes 2 2) (t : ℚ) (w : DetWitness) :=
  Box.SubOK ⟨t,t⟩ (P 0 0) w.a ∧ Box.SubOK ⟨t,t⟩ (P 1 1) w.d ∧
  Box.MulOK w.a w.d w.diag ∧ Box.MulOK (P 0 1) (P 1 0) w.offDiag ∧
  Box.SubOK w.diag w.offDiag w.det

theorem char2_enclosed {P : Boxes 2 2} (A : Family P) (t : ℚ) (w : DetWitness)
    (ok : DetOK P t w) : w.det.Holds (char2 A.val t) := by
  have h : (Box.mk t t).Holds t := ⟨le_rfl, le_rfl⟩
  exact Box.holds_sub
    (Box.holds_mul (Box.holds_sub h (A.property 0 0) ok.1)
      (Box.holds_sub h (A.property 1 1) ok.2.1) ok.2.2.1)
    (Box.holds_mul (A.property 0 1) (A.property 1 0) ok.2.2.2.1) ok.2.2.2.2

def TwoEigenvalues (A : Reals 2 2) (low high : Box) : Prop :=
  ∃ u v : ℝ, low.Holds u ∧ high.Holds v ∧ u < v ∧
    ∀ t : ℝ, Module.End.HasEigenvalue A.toLin' t ↔ t = u ∨ t = v

abbrev BracketsOK (l h : Box) (p q r s : DetWitness) :=
  l.lo ≤ l.hi ∧ l.hi < h.lo ∧ h.lo ≤ h.hi ∧
  0 ≤ p.det.lo ∧ q.det.hi ≤ 0 ∧ r.det.hi ≤ 0 ∧ 0 ≤ s.det.lo

theorem isolated_pair {P : Boxes 2 2} (A : Family P) {l h : Box} (p q r s : DetWitness)
    (cp : DetOK P l.lo p) (cq : DetOK P l.hi q) (cr : DetOK P h.lo r) (cs : DetOK P h.hi s)
    (ok : BracketsOK l h p q r s) : TwoEigenvalues A.val l h := by
  obtain ⟨hl, gap, hh, hp, hq, hr, hs⟩ := ok
  have cont : Continuous (char2 A.val) := by unfold char2; fun_prop
  obtain ⟨u, hu, hzu⟩ := intermediate_value_Icc' (by exact_mod_cast hl : (l.lo:ℝ) ≤ l.hi)
    cont.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from
      ⟨(char2_enclosed A _ q cq).2.trans (by exact_mod_cast hq),
       (by exact_mod_cast hp : (0:ℝ) ≤ p.det.lo).trans (char2_enclosed A _ p cp).1⟩)
  obtain ⟨v, hv, hzv⟩ := intermediate_value_Icc (by exact_mod_cast hh : (h.lo:ℝ) ≤ h.hi)
    cont.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from
      ⟨(char2_enclosed A _ r cr).2.trans (by exact_mod_cast hr),
       (by exact_mod_cast hs : (0:ℝ) ≤ s.det.lo).trans (char2_enclosed A _ s cs).1⟩)
  have huv := hu.2.trans_lt ((by exact_mod_cast gap : (l.hi:ℝ) < h.lo).trans_le hv.1)
  refine ⟨u, v, hu, hv, huv, fun t => ?_⟩
  rw [eigen_iff]
  constructor
  · intro ht
    unfold char2 at hzu hzv ht
    have ha : (u-v) * (u+v-A.val 0 0-A.val 1 1) = 0 := by linarith
    have hb := (mul_eq_zero.mp ha).resolve_left (sub_ne_zero.mpr huv.ne)
    suffices prod : (t-u)*(t-v) = 0 by simpa only [mul_eq_zero, sub_eq_zero] using prod
    linear_combination ht - hzu - (t-u) * hb
  · rintro (rfl|rfl) <;> assumption

end Intval2Lean
