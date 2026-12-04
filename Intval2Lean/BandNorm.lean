import Intval2Lean.OperatorNorm
import Intval2Lean.Labels

namespace Intval2Lean.BandNorm
open Quad

/-- Each coefficient includes its own checked bound. Selectors only index these values. -/
structure Cell (cap : ℚ) where
  box : Box
  ok : box.lo ≤ box.hi ∧ box.BoundedBy cap

structure Band (m : ℕ) where
  offset : ℤ
  cap : ℚ
  nonneg : 0 ≤ cap
  cell : Fin m → Cell cap

def lookup {m} (i : Fin m) (k : ℤ) : List (Band m) → Box
  | [] => zeroBox
  | b::bs => if k=b.offset then (b.cell i).box else lookup i k bs

def model {m} (n : ℕ) (bs : List (Band m)) : Boxes m n :=
  fun i j => lookup i ((j.val:ℤ)-i.val) bs

private theorem lookup_valid {m} (i : Fin m) (k : ℤ) (bs : List (Band m)) :
    (lookup i k bs).lo ≤ (lookup i k bs).hi := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih =>
    by_cases h : k=b.offset
    · simpa [lookup,h] using (b.cell i).ok.1
    · simpa [lookup,h] using ih

theorem valid {m n} (bs : List (Band m)) : Valid (model n bs) :=
  fun i j => lookup_valid i ((j.val:ℤ)-i.val) bs

def mass {m} : List (Band m) → ℚ
  | [] => 0
  | b::bs => b.cap + mass bs

private def majorant {m} (k : ℤ) : List (Band m) → ℝ
  | [] => 0
  | b::bs => (if k=b.offset then (b.cap:ℝ) else 0) + majorant k bs

private theorem majorant_nonneg {m} (k : ℤ) (bs : List (Band m)) : 0 ≤ majorant k bs := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih =>
    apply add_nonneg _ ih
    split_ifs
    · exact_mod_cast b.nonneg
    · exact le_rfl

private theorem bounded {m} (i : Fin m) (k : ℤ) (bs : List (Band m)) {x : ℝ}
    (hx : (lookup i k bs).Holds x) : |x| ≤ majorant k bs := by
  induction bs with
  | nil =>
    have z : x=0 := le_antisymm (by simpa [lookup,zeroBox] using hx.2) (by simpa [lookup,zeroBox] using hx.1)
    simp [z,majorant]
  | cons b bs ih =>
    by_cases eq : k=b.offset
    · simp only [lookup,eq,if_true] at hx
      simp only [majorant,eq,if_true]
      have h := (b.cell i).ok.2
      apply (abs_le.mpr ⟨(by exact_mod_cast h.1 : -(b.cap:ℝ) ≤ (b.cell i).box.lo).trans hx.1,
        hx.2.trans (by exact_mod_cast h.2)⟩).trans
      exact le_add_of_nonneg_right (majorant_nonneg _ _)
    · exact (by simpa [majorant,eq] using ih (by simpa [lookup,eq] using hx))

private theorem sum_majorant {m t} (bs : List (Band m)) (f : Fin t → ℤ) (inj : Function.Injective f) :
    ∑ k, majorant (f k) bs ≤ (mass bs:ℝ) := by
  induction bs with
  | nil => simp [majorant,mass]
  | cons b bs ih =>
    simp only [majorant,mass,Finset.sum_add_distrib,Rat.cast_add]
    apply add_le_add _ ih
    by_cases h : ∃ j, f j=b.offset
    · obtain ⟨j,eq⟩ := h
      simp [←eq,inj.eq_iff]
    · simp only [not_exists] at h
      simpa [h] using (Rat.cast_nonneg.mpr b.nonneg : (0:ℝ) ≤ b.cap)

private theorem entry_le {m n} (A : Reals m n) (i : Fin m) (j : Fin n) : |A i j| ≤ spectralNorm A := by
  open scoped Matrix.Norms.L2Operator in
    have op := Matrix.l2_opNorm_mulVec A (PiLp.single (β:=fun _ : Fin n => ℝ) 2 j (1:ℝ))
    change ‖WithLp.toLp 2 (A.mulVec (Pi.single j 1))‖ ≤ ‖A‖ * ‖PiLp.single (β:=fun _ : Fin n => ℝ) 2 j (1:ℝ)‖ at op
    simp only [Matrix.mulVec_single_one, PiLp.norm_single, norm_one, mul_one] at op
    exact (PiLp.norm_apply_le (WithLp.toLp 2 (fun k => A k j)) i).trans op

theorem enclosed {m n} (bs : List (Band m)) (s : Box) (i : Fin m) (j : Fin n)
    (ok : s.lo ≤ (model n bs i j).mig ∧ 0 ≤ mass bs ∧ mass bs ≤ s.hi)
    (A : Family (model n bs)) : s.Holds (spectralNorm A.val) := by
  have mag := Box.absolute (s:=⟨(model n bs i j).mig,(model n bs i j).mag⟩) (A.property i j) ⟨le_rfl,le_rfl⟩
  refine ⟨(by exact_mod_cast ok.1 : (s.lo:ℝ) ≤ (model n bs i j).mig).trans (mag.1.trans (entry_le _ i j)), ?_⟩
  apply schur_upper _ (mass bs) (mass bs) s.hi
  · intro i
    exact (Finset.sum_le_sum fun j _ => bounded _ _ _ (A.property i j)).trans
      (sum_majorant bs (fun j : Fin n => (j.val:ℤ)-i.val) (by intro a b h; apply Fin.ext; dsimp at h; omega))
  · intro j
    exact (Finset.sum_le_sum fun i _ => bounded _ _ _ (A.property i j)).trans
      (sum_majorant bs (fun i : Fin m => (j.val:ℤ)-i.val) (by intro a b h; apply Fin.ext; dsimp at h; omega))
  · exact ⟨ok.2.1,ok.2.1.trans ok.2.2,by nlinarith [mul_self_le_mul_self ok.2.1 ok.2.2]⟩

end Intval2Lean.BandNorm
