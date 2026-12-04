import Intval2Lean.Functions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace Intval2Lean.Functions
open LeanCert.Core

macro "intval2lean_angle" : tactic =>
  `(tactic| first | (solve | norm_num) | (norm_num; linarith only [Real.pi_gt_d20, Real.pi_lt_d20]))

def ratio (a b : IntervalRat) : Option IntervalRat :=
  if h : b.containsZero then none else some (a.mul (IntervalRat.invNonzero ⟨b,h⟩))

theorem ratio_mem {a b s : IntervalRat} {x y : ℝ} (hx : x ∈ a) (hy : y ∈ b)
    (h : ratio a b = some s) : x/y ∈ s := by
  unfold ratio at h
  split at h
  · contradiction
  next nz =>
    cases h
    have yn : y ≠ 0 := by
      rintro rfl
      exact nz ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩
    exact IntervalRat.mem_mul hx (IntervalRat.mem_invNonzero (I:=⟨b,nz⟩) hy yn)

inductive Forward where
  | sin | cos | tan | sinh | cosh | tanh

def forward (f : Forward) (a : IntervalRat) (depth : Nat) : Option IntervalRat :=
  match f with
  | .sin => some (a.sinComputableReduced depth)
  | .cos => some (a.cosComputableReduced depth)
  | .tan => ratio (a.sinComputableReduced depth) (a.cosComputableReduced depth)
  | .sinh => some (a.sinhComputable depth)
  | .cosh => some (a.coshComputable depth)
  | .tanh => ratio (a.sinhComputable depth) (a.coshComputable depth)

noncomputable def Forward.fn : Forward → ℝ → ℝ
  | .sin => Real.sin | .cos => Real.cos | .tan => Real.tan
  | .sinh => Real.sinh | .cosh => Real.cosh | .tanh => Real.tanh

theorem forward_mem (f : Forward) {a s : IntervalRat} {x : ℝ} (hx : x ∈ a) (d : Nat)
    (h : forward f a d = some s) : f.fn x ∈ s := by
  cases f <;> simp only [forward,Forward.fn,Option.some.injEq] at *
  · subst s; exact IntervalRat.mem_sinComputableReduced hx d
  · subst s; exact IntervalRat.mem_cosComputableReduced hx d
  · rw [Real.tan_eq_sin_div_cos]; exact ratio_mem (IntervalRat.mem_sinComputableReduced hx d) (IntervalRat.mem_cosComputableReduced hx d) h
  · subst s; exact IntervalRat.mem_sinhComputable hx d
  · subst s; exact IntervalRat.mem_coshComputable hx d
  · rw [Real.tanh_eq_sinh_div_cosh]; exact ratio_mem (IntervalRat.mem_sinhComputable hx d) (IntervalRat.mem_coshComputable hx d) h

def forwardCovered (f : Forward) (a : IntervalRat) (d : Nat) (s : Box) : Bool :=
  match forward f a d with
  | some b => decide (s.lo ≤ b.lo ∧ b.hi ≤ s.hi)
  | none => false
theorem forward_box (f : Forward) (a s : Box) (d : Nat) (v : a.lo ≤ a.hi)
    (ok : forwardCovered f (toInterval a v) d s) {x : ℝ} (hx : a.Holds x) : s.Holds (f.fn x) := by
  unfold forwardCovered at ok
  split at ok
  next b h => exact Box.narrow (a:=⟨b.lo,b.hi⟩) (forward_mem f hx d h) (of_decide_eq_true ok)
  next => contradiction

def forwardSide (f : Forward) (q bound : ℚ) (d : Nat) (upper : Bool) : Bool :=
  match forward f (IntervalRat.singleton q) d with
  | none => false
  | some b => if upper then decide (b.hi ≤ bound) else decide (bound ≤ b.lo)

theorem point_le (f : Forward) (q v : ℚ) (d : Nat) (h : forwardSide f q v d true) : f.fn q ≤ v := by
  unfold forwardSide at h
  split at h
  next => contradiction
  next b eq => exact (forward_mem f (IntervalRat.mem_singleton q) d eq).2.trans (by exact_mod_cast of_decide_eq_true h)
theorem le_point (f : Forward) (q v : ℚ) (d : Nat) (h : forwardSide f q v d false) : (v:ℝ) ≤ f.fn q := by
  unfold forwardSide at h
  split at h
  next => contradiction
  next b eq => exact (by exact_mod_cast of_decide_eq_true h : (v:ℝ) ≤ b.lo).trans (forward_mem f (IntervalRat.mem_singleton q) d eq).1

theorem asin_bounds {a s : Box} {x : ℝ} (hx : a.Holds x) (dom : -1 ≤ a.lo ∧ a.hi ≤ 1)
    (lo : (s.lo:ℝ) ≤ -(Real.pi/2) ∨ ((s.lo:ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) ∧ Real.sin s.lo ≤ a.lo))
    (hi : Real.pi/2 ≤ (s.hi:ℝ) ∨ ((s.hi:ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) ∧ (a.hi:ℝ) ≤ Real.sin s.hi)) :
    s.Holds (Real.arcsin x) := by
  have d : x ∈ Set.Icc (-1:ℝ) 1 := ⟨(by exact_mod_cast dom.1 : (-1:ℝ) ≤ a.lo).trans hx.1,
    hx.2.trans (by exact_mod_cast dom.2)⟩
  constructor
  · rcases lo with h|⟨r,h⟩
    · exact h.trans (Real.arcsin_mem_Icc x).1
    · exact (Real.le_arcsin_iff_sin_le r d).2 (h.trans hx.1)
  · rcases hi with h|⟨r,h⟩
    · exact (Real.arcsin_mem_Icc x).2.trans h
    · exact (Real.arcsin_le_iff_le_sin d r).2 (hx.2.trans h)

theorem acos_bounds {a s : Box} {x : ℝ} (hx : a.Holds x) (dom : -1 ≤ a.lo ∧ a.hi ≤ 1)
    (lo : (s.lo:ℝ) ≤ 0 ∨ ((s.lo:ℝ) ∈ Set.Icc 0 Real.pi ∧ (a.hi:ℝ) ≤ Real.cos s.lo))
    (hi : Real.pi ≤ (s.hi:ℝ) ∨ ((s.hi:ℝ) ∈ Set.Icc 0 Real.pi ∧ Real.cos s.hi ≤ a.lo)) :
    s.Holds (Real.arccos x) := by
  have eq := Real.cos_arccos ((by exact_mod_cast dom.1 : (-1:ℝ) ≤ a.lo).trans hx.1)
    (hx.2.trans (by exact_mod_cast dom.2))
  have rr : Real.arccos x ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg x,Real.arccos_le_pi x⟩
  constructor
  · rcases lo with h|⟨r,h⟩
    · exact h.trans rr.1
    · exact (Real.strictAntiOn_cos.le_iff_ge rr r).1 (by rw [eq]; exact hx.2.trans h)
  · rcases hi with h|⟨r,h⟩
    · exact rr.2.trans h
    · exact (Real.strictAntiOn_cos.le_iff_ge r rr).1 (by rw [eq]; exact h.trans hx.1)

theorem acosh_bounds {a s : Box} {x : ℝ} (hx : a.Holds x) (dom : 1 ≤ a.lo)
    (lo : (s.lo:ℝ) ≤ 0 ∨ (0 ≤ (s.lo:ℝ) ∧ Real.cosh s.lo ≤ a.lo))
    (hi : 0 ≤ (s.hi:ℝ) ∧ (a.hi:ℝ) ≤ Real.cosh s.hi) : s.Holds (Real.arcosh x) := by
  have d := (by exact_mod_cast dom : (1:ℝ) ≤ a.lo).trans hx.1
  have inv := Real.cosh_arcosh d
  have nn := Real.arcosh_nonneg d
  constructor
  · rcases lo with l|⟨l,h⟩
    · exact l.trans nn
    · simpa [abs_of_nonneg l, abs_of_nonneg nn] using Real.cosh_le_cosh.mp (show Real.cosh s.lo ≤ Real.cosh (Real.arcosh x) by rw [inv]; exact h.trans hx.1)
  · simpa [abs_of_nonneg hi.1,abs_of_nonneg nn] using Real.cosh_le_cosh.mp (show Real.cosh (Real.arcosh x) ≤ Real.cosh s.hi by rw [inv]; exact hx.2.trans hi.2)

theorem sinc_zero {x : ℝ} {s : Box} (hx : (⟨0,0⟩ : Box).Holds x) (ok : s.ContainsRat 1) :
    s.Holds (Real.sinc (Real.pi*x)) := by
  obtain rfl : x=0 := le_antisymm (by simpa using hx.2) (by simpa using hx.1)
  simpa using Box.holds_rat ok

end Intval2Lean.Functions
