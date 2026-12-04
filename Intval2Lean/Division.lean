import Intval2Lean.Range
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Intval2Lean

def points {m n} (R : Rats m n) : Boxes m n := fun i j => ⟨R i j, R i j⟩
def pointFamily {m n} (R : Rats m n) : Family (points R) :=
  ⟨fun i j => (R i j : ℝ), fun _ _ => ⟨le_rfl, le_rfl⟩⟩

-- A positive column-dominance margin after right preconditioning.
abbrev DomOK {n} (C : Boxes n n) (w : Rats n n) (d : ℚ) :=
  0 < d ∧ ∀ j, (∀ k, k ≠ j → -(w k j) ≤ (C k j).lo ∧ (C k j).hi ≤ w k j) ∧
    d + ∑ k ∈ Finset.univ.erase j, w k j ≤ (C j j).lo

abbrev ErrorOK {m n} (E S : Boxes m n) (X : Rats m n) (r : Fin m → ℚ) (d : ℚ) :=
  ∀ i j, -(r i * d) ≤ (E i j).lo ∧ (E i j).hi ≤ r i * d ∧
    (S i j).lo ≤ X i j - r i ∧ X i j + r i ≤ (S i j).hi

private theorem dominance {n} {C : Boxes n n} (V : Family C) {w : Rats n n} {d : ℚ}
    (ok : DomOK C w d) (j : Fin n) :
    (d:ℝ) + ∑ k ∈ Finset.univ.erase j, |V.val k j| ≤ V.val j j := by
  have hw : (∑ k ∈ Finset.univ.erase j, |V.val k j|) ≤
      ∑ k ∈ Finset.univ.erase j, (w k j : ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    have h := ((ok.2 j).1 k (Finset.mem_erase.mp hk).1)
    exact abs_le.mpr ⟨(by exact_mod_cast h.1 : -(w k j:ℝ) ≤ (C k j).lo).trans
      (V.property k j).1, (V.property k j).2.trans (by exact_mod_cast h.2)⟩
  exact (add_le_add le_rfl hw).trans ((by exact_mod_cast (ok.2 j).2 :
    (d:ℝ) + ∑ k ∈ Finset.univ.erase j, (w k j : ℝ) ≤ ((C j j).lo:ℝ)).trans (V.property j j).1)

theorem peak_bound {m n} (Y : Reals m n) (C : Reals n n) (i : Fin m) (k : Fin n)
    {d r : ℝ} (hd : 0 < d)
    (hdom : ∀ j, d + ∑ u ∈ Finset.univ.erase j, |C u j| ≤ C j j)
    (hres : ∀ j, |(Y * C) i j| ≤ r * d) : |Y i k| ≤ r := by
  classical
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun u => |Y i u|)
    ⟨k, Finset.mem_univ _⟩
  have hsum : |∑ u ∈ Finset.univ.erase j, Y i u * C u j| ≤
      |Y i j| * ∑ u ∈ Finset.univ.erase j, |C u j| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hmax u (Finset.mem_univ _)) (abs_nonneg _)
  have identity : Y i j * C j j = (Y * C) i j - ∑ u ∈ Finset.univ.erase j, Y i u * C u j := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    abel
  have hprod : |Y i j| * C j j ≤ r*d + |Y i j| * ∑ u ∈ Finset.univ.erase j, |C u j| :=
    calc
      _ ≤ |Y i j| * |C j j| := mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
      _ = |(Y*C) i j - ∑ u ∈ Finset.univ.erase j, Y i u * C u j| := by rw [← abs_mul, identity]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (hres j) hsum)
  apply (hmax k (Finset.mem_univ _)).trans
  apply (le_of_mul_le_mul_right _ hd)
  linarith [mul_le_mul_of_nonneg_left (hdom j) (abs_nonneg (Y i j))]

/-- A single certificate proves both universal regularity and the quotient enclosure. -/
theorem enclosed_right_div {m n} {P : Boxes m n} {Q C : Boxes n n} {E S : Boxes m n}
    (A : Family P) (B : Family Q) (R : Reals n n) (X : Rats m n)
    (hc : Encloses C (B.val * R))
    (he : Encloses E (A.val * R - (pointFamily X).val * (B.val * R)))
    (w : Rats n n) (r : Fin m → ℚ) (d : ℚ)
    (dom : DomOK C w d) (err : ErrorOK E S X r d) :
    B.val.det ≠ 0 ∧ Encloses S (A.val * B.val⁻¹) := by
  let V := B.val * R
  have hd : (0:ℝ) < d := by exact_mod_cast dom.1
  have hdom := dominance (⟨V, hc⟩ : Family C) dom
  have hn : V.det ≠ 0 := by
    apply det_ne_zero_of_sum_col_lt_diag
    intro j
    simp only [Real.norm_eq_abs]
    exact (lt_of_lt_of_le (by linarith : (∑ k ∈ Finset.univ.erase j, |V k j|) <
      (d:ℝ) + ∑ k ∈ Finset.univ.erase j, |V k j|) (hdom j)).trans_le (le_abs_self _)
  have hb : B.val.det ≠ 0 := fun hb => hn (by simp [V, Matrix.det_mul, hb])
  refine ⟨hb, ?_⟩
  let Y := A.val * B.val⁻¹ - (pointFamily X).val
  have hY : Y * V = A.val * R - (pointFamily X).val * V := by
    simp [Y, V, Matrix.sub_mul, ← Matrix.mul_assoc, B.val.nonsing_inv_mul_cancel_right _ (isUnit_iff_ne_zero.mpr hb)]
  intro i k
  have hr j : |(Y * V) i j| ≤ (r i:ℝ) * (d:ℝ) := by
    rw [hY, abs_le]
    have h := he i j
    exact ⟨(by exact_mod_cast (err i j).1 : -((r i:ℝ)*(d:ℝ)) ≤ (E i j).lo).trans h.1,
      h.2.trans (by exact_mod_cast (err i j).2.1)⟩
  have hy := abs_le.mp (peak_bound Y V i k hd hdom hr)
  change -((r i):ℝ) ≤ (A.val * B.val⁻¹) i k - (X i k:ℝ) ∧ _ at hy
  have lo : ((S i k).lo:ℝ) ≤ (X i k:ℝ) - (r i:ℝ) := by exact_mod_cast (err i k).2.2.1
  have hi : (X i k:ℝ) + (r i:ℝ) ≤ ((S i k).hi:ℝ) := by exact_mod_cast (err i k).2.2.2
  change _ ∧ (A.val * B.val⁻¹) i k - (X i k:ℝ) ≤ (r i:ℝ) at hy
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

end Intval2Lean
