import Intval2Lean.Matrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Intval2Lean.RadixProduct

abbrev Integers (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ

def pack {n} (b : ℤ) (x : Fin n → ℤ) : ℤ := ∑ j, x j * b ^ j.val

theorem pack_succ {n} (b : ℤ) (x : Fin (n+1) → ℤ) :
    pack b x = x 0 + b * pack b (fun j => x j.succ) := by
  rw [pack, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, pack, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Uniqueness for signed digits, including negative intermediate dot products. -/
private theorem digits_zero {b : ℤ} (hb : 0 < b) {n} (x : Fin n → ℤ)
    (small : ∀ j, |x j| < b) (h : pack b x = 0) : ∀ j, x j = 0 := by
  induction n with
  | zero => exact fun j => j.elim0
  | succ n ih =>
    rw [pack_succ] at h
    have dv : b ∣ x 0 := ⟨-pack b (fun j => x j.succ), by rw [mul_neg]; linarith⟩
    have z : x 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by
      exact_mod_cast (show ((x 0).natAbs:ℤ) < (b.natAbs:ℤ) by
        simpa only [Int.natCast_natAbs,abs_of_pos hb] using small 0))
    rw [z, zero_add] at h
    exact Fin.cases z (ih _ (fun j => small j.succ) ((mul_eq_zero.mp h).resolve_left hb.ne'))

/-- Equality of two packed scores determines every digit when their differences fit the base. -/
theorem eq_of_pack_eq {n} {b : ℤ} (hb : 0 < b) (x y : Fin n → ℤ)
    (small : ∀ j, |x j - y j| < b) (h : pack b x = pack b y) : ∀ j, x j = y j := by
  have hz : pack b (fun j => x j - y j) = 0 := by
    simpa only [pack,sub_mul,Finset.sum_sub_distrib,sub_eq_zero] using h
  exact fun j => sub_eq_zero.mp (digits_zero hb _ small hz j)

abbrev Capped {m n} (A : Integers m n) (a : ℤ) := ∀ i j, |A i j| ≤ a

/-- A single exact integer per row certifies a whole row of the product. -/
theorem exact_mul {m n p} (A : Integers m n) (B : Integers n p) (C : Integers m p)
    (r : Fin n → ℤ) (b a d c : ℤ) (hb : 0 < b ∧ 0 ≤ a ∧ 0 ≤ d ∧ (n:ℤ)*a*d+c < b)
    (ha : Capped A a) (hd : Capped B d) (hc : Capped C c)
    (right : ∀ k, pack b (B k) = r k)
    (check : ∀ i, ∑ k, A i k * r k = pack b (C i)) : A*B = C := by
  ext i j
  have small k : |(A*B) i k - C i k| < b := by
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun t _ =>
      (mul_le_mul (ha i t) (hd t k) (abs_nonneg _) hb.2.1))
    have bound : |(A*B) i k| ≤ (n:ℤ)*a*d := by
      rw [Matrix.mul_apply]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      simpa [abs_mul, mul_assoc] using hsum
    exact ((abs_sub _ _).trans (add_le_add bound (hc i k))).trans_lt hb.2.2.2
  have packed : pack b (fun k => (A*B) i k - C i k) = 0 := by
    unfold pack
    simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    change _ = pack b (C i)
    rw [← check i]
    simp only [Matrix.mul_apply,Finset.sum_mul,← right,pack,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm
  exact sub_eq_zero.mp (digits_zero hb.1 _ small packed j)

def atRow {n : ℕ} (data : Array ℤ) (j : Fin n) : ℤ := data[j.val]?.getD 0
def matrix {m n : ℕ} (data : Array (Array ℤ)) : Integers m n :=
  fun i => atRow (data[i.val]?.getD #[])

def model {m n} (A : Integers m n) (d : ℕ) : Boxes m n :=
  fun i j => let q : ℚ := (A i j:ℚ)/d; ⟨q,q⟩

theorem valid {m n} (A : Integers m n) (d : ℕ) : Valid (model A d) := fun _ _ => le_rfl

private theorem value {m n} {A : Integers m n} {d : ℕ} (X : Family (model A d)) (i j) :
    X.val i j = (A i j:ℝ)/d := by
  have h := X.property i j
  simpa [model] using le_antisymm h.2 h.1

theorem enclosed {m n p} {A : Integers m n} {B : Integers n p} {C : Integers m p}
    (da db : ℕ) (h : A*B = C) (X : Family (model A da)) (Y : Family (model B db)) :
    Encloses (model C (da*db)) (X.val*Y.val) := by
  subst C
  intro i j
  have eq : (X.val*Y.val) i j = (((A*B) i j : ℤ):ℝ)/(da*db) := by
    simp only [Matrix.mul_apply, value X, value Y, Int.cast_sum, Int.cast_mul, div_eq_mul_inv, Finset.sum_mul, mul_inv_rev]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [eq]
  simp [model, Box.Holds]

end Intval2Lean.RadixProduct
