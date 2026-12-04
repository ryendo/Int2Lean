import Intval2Lean.Audit
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace Intval2Lean

structure Box where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

namespace Box

def Holds (a : Box) (x : ℝ) : Prop := (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

theorem holds_iff_mem_Icc (a : Box) (x : ℝ) : a.Holds x ↔ x ∈ Set.Icc (a.lo : ℝ) (a.hi : ℝ) := Iff.rfl

def BoundedBy (a : Box) (w : ℚ) : Prop := -w ≤ a.lo ∧ a.hi ≤ w
instance (a : Box) (w : ℚ) : Decidable (a.BoundedBy w) :=
  inferInstanceAs (Decidable (-w ≤ a.lo ∧ a.hi ≤ w))

abbrev ContainsRat (s : Box) (q : ℚ) := s.lo ≤ q ∧ q ≤ s.hi
abbrev AddOK (a b s : Box) := s.lo ≤ a.lo + b.lo ∧ a.hi + b.hi ≤ s.hi
abbrev SubOK (a b s : Box) := s.lo ≤ a.lo - b.hi ∧ a.hi - b.lo ≤ s.hi
abbrev MulOK (a b s : Box) :=
  s.ContainsRat (a.lo * b.lo) ∧ s.ContainsRat (a.lo * b.hi) ∧
  s.ContainsRat (a.hi * b.lo) ∧ s.ContainsRat (a.hi * b.hi)

theorem holds_rat {s : Box} {q : ℚ} (h : s.ContainsRat q) : s.Holds q :=
  ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem holds_add {a b s : Box} {x y : ℝ} (h : a.Holds x) (g : b.Holds y)
    (ok : AddOK a b s) : s.Holds (x+y) :=
  ⟨(by exact_mod_cast ok.1 : (s.lo:ℝ) ≤ a.lo + (b.lo:ℝ)).trans (add_le_add h.1 g.1),
   (add_le_add h.2 g.2).trans (by exact_mod_cast ok.2)⟩

theorem holds_sub {a b s : Box} {x y : ℝ} (h : a.Holds x) (g : b.Holds y)
    (ok : SubOK a b s) : s.Holds (x-y) :=
  ⟨(by exact_mod_cast ok.1 : (s.lo:ℝ) ≤ a.lo - (b.hi:ℝ)).trans (sub_le_sub h.1 g.2),
   (sub_le_sub h.2 g.1).trans (by exact_mod_cast ok.2)⟩

private theorem between_mul {l h x c L U : ℝ} (hx : l ≤ x ∧ x ≤ h)
    (hl : L ≤ l*c ∧ l*c ≤ U) (hh : L ≤ h*c ∧ h*c ≤ U) : L ≤ x*c ∧ x*c ≤ U := by
  rcases le_total 0 c with hc | hc
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hx.1 hc),
      (mul_le_mul_of_nonneg_right hx.2 hc).trans hh.2⟩
  · exact ⟨hh.1.trans (mul_le_mul_of_nonpos_right hx.2 hc),
      (mul_le_mul_of_nonpos_right hx.1 hc).trans hl.2⟩

theorem holds_mul {a b s : Box} {x y : ℝ} (h : a.Holds x) (g : b.Holds y)
    (ok : MulOK a b s) : s.Holds (x*y) := by
  apply between_mul h
  · rw [mul_comm _ y]
    apply between_mul g
    · simpa [Holds, mul_comm] using holds_rat ok.1
    · simpa [Holds, mul_comm] using holds_rat ok.2.1
  · rw [mul_comm _ y]
    apply between_mul g
    · simpa [Holds, mul_comm] using holds_rat ok.2.2.1
    · simpa [Holds, mul_comm] using holds_rat ok.2.2.2

end Box
end Intval2Lean
