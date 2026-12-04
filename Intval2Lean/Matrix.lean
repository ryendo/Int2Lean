import Intval2Lean.Interval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.BigOperators

namespace Intval2Lean

abbrev Boxes (m n : ℕ) := Matrix (Fin m) (Fin n) Box
abbrev Rats (m n : ℕ) := Matrix (Fin m) (Fin n) ℚ
abbrev Reals (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
def Encloses {m n} (S : Boxes m n) (A : Reals m n) : Prop := ∀ i j, (S i j).Holds (A i j)
abbrev Family {m n} (S : Boxes m n) := {A : Reals m n // Encloses S A}
abbrev Valid {m n} (S : Boxes m n) := ∀ i j, (S i j).lo ≤ (S i j).hi

theorem enclosed_add {m n} {P Q S : Boxes m n}
    (ok : ∀ i j, Box.AddOK (P i j) (Q i j) (S i j)) (A : Family P) (B : Family Q) :
    Encloses S (A.val + B.val) :=
  fun i j => Box.holds_add (A.property i j) (B.property i j) (ok i j)

theorem enclosed_sub {m n} {P Q S : Boxes m n}
    (ok : ∀ i j, Box.SubOK (P i j) (Q i j) (S i j)) (A : Family P) (B : Family Q) :
    Encloses S (A.val - B.val) :=
  fun i j => Box.holds_sub (A.property i j) (B.property i j) (ok i j)

abbrev Terms (m n p : ℕ) := Fin m → Fin p → Fin n → Box
abbrev DotOK {m n p} (P : Boxes m n) (Q : Boxes n p) (S : Boxes m p) (T : Terms m n p) :=
  ∀ i j, (∀ k, Box.MulOK (P i k) (Q k j) (T i j k)) ∧
    (S i j).lo ≤ ∑ k, (T i j k).lo ∧ (∑ k, (T i j k).hi) ≤ (S i j).hi

theorem enclosed_mul {m n p} {P : Boxes m n} {Q : Boxes n p} {S : Boxes m p}
    (T : Terms m n p) (ok : DotOK P Q S T) (A : Family P) (B : Family Q) :
    Encloses S (A.val * B.val) := by
  intro i j
  have h := ok i j
  have ht k := Box.holds_mul (A.property i k) (B.property k j) (h.1 k)
  constructor
  · exact (by exact_mod_cast h.2.1 : ((S i j).lo:ℝ) ≤ ∑ k, ((T i j k).lo:ℝ)).trans
      (Finset.sum_le_sum fun k _ => (ht k).1)
  · exact (Finset.sum_le_sum fun k _ => (ht k).2).trans
      (by exact_mod_cast h.2.2 : (∑ k, ((T i j k).hi:ℝ)) ≤ (S i j).hi)

end Intval2Lean
