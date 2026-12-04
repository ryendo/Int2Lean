import Intval2Lean.Diagonal
import Mathlib.Analysis.Real.Sqrt

namespace Intval2Lean.Box

theorem narrow {a s : Box} {x : ℝ} (hx : a.Holds x) (ok : s.lo ≤ a.lo ∧ a.hi ≤ s.hi) :
    s.Holds x := ⟨(by exact_mod_cast ok.1 : (s.lo:ℝ) ≤ a.lo).trans hx.1,
      hx.2.trans (by exact_mod_cast ok.2)⟩

def mig (a : Box) : ℚ := max 0 (max a.lo (-a.hi))
def mag (a : Box) : ℚ := max (-a.lo) a.hi

theorem absolute {a s : Box} {x : ℝ} (h : a.Holds x) (ok : s.lo ≤ mig a ∧ mag a ≤ s.hi) :
    s.Holds |x| := by
  obtain ⟨l,u⟩ := h
  have h1 : (s.lo:ℝ) ≤ max 0 (max (a.lo:ℝ) (-a.hi)) := by exact_mod_cast ok.1
  have h2 : max (-(a.lo:ℝ)) a.hi ≤ s.hi := by exact_mod_cast ok.2
  exact ⟨h1.trans (max_le (abs_nonneg _) (max_le (l.trans (le_abs_self _))
    ((neg_le_neg u).trans (neg_le_abs _)))), abs_le.mpr ⟨by grind, by grind⟩⟩

theorem square {a s : Box} {x : ℝ} (hx : a.Holds x)
    (ok : s.lo ≤ (mig a)^2 ∧ (mag a)^2 ≤ s.hi) : s.Holds (x^2) := by
  have h := absolute (s:=⟨mig a,mag a⟩) hx ⟨le_rfl,le_rfl⟩
  have hn : (0:ℝ) ≤ mig a := by exact_mod_cast (le_max_left 0 (max a.lo (-a.hi)))
  have lo := pow_le_pow_left₀ hn h.1 2
  have hi := pow_le_pow_left₀ (abs_nonneg x) h.2 2
  rw [sq_abs] at lo hi
  exact ⟨(by exact_mod_cast ok.1 : (s.lo:ℝ) ≤ (mig a:ℝ)^2).trans lo,
    hi.trans (by exact_mod_cast ok.2)⟩

theorem evenPower {a s : Box} {x : ℝ} (n : Nat) (parity : Even n) (hx : a.Holds x)
    (ok : s.lo ≤ (mig a)^n ∧ (mag a)^n ≤ s.hi) : s.Holds (x^n) := by
  have h := absolute (s:=⟨mig a,mag a⟩) hx ⟨le_rfl,le_rfl⟩
  have hn : (0:ℝ) ≤ mig a := by exact_mod_cast (le_max_left 0 (max a.lo (-a.hi)))
  have lo := pow_le_pow_left₀ hn h.1 n
  have hi := pow_le_pow_left₀ (abs_nonneg x) h.2 n
  rw [parity.pow_abs] at lo hi
  exact ⟨(by exact_mod_cast ok.1 : (s.lo:ℝ) ≤ (mig a:ℝ)^n).trans lo,
    hi.trans (by exact_mod_cast ok.2)⟩

theorem oddPower {a s : Box} {x : ℝ} (n : Nat) (parity : Odd n) (hx : a.Holds x)
    (ok : s.lo ≤ a.lo^n ∧ a.hi^n ≤ s.hi) : s.Holds (x^n) :=
  ⟨(by exact_mod_cast ok.1 : (s.lo:ℝ) ≤ (a.lo:ℝ)^n).trans (parity.pow_le_pow.mpr hx.1),
    (parity.pow_le_pow.mpr hx.2).trans (by exact_mod_cast ok.2)⟩

theorem root {a s : Box} {x : ℝ} (hx : a.Holds x)
    (ok : 0 ≤ a.lo ∧ (s.lo ≤ 0 ∨ s.lo^2 ≤ a.lo) ∧ 0 ≤ s.hi ∧ a.hi ≤ s.hi^2) :
    s.Holds (Real.sqrt x) := by
  have hx0 : 0 ≤ x := (by exact_mod_cast ok.1 : (0:ℝ) ≤ a.lo).trans hx.1
  constructor
  · rcases ok.2.1 with h|h
    · exact (by exact_mod_cast h : (s.lo:ℝ) ≤ 0).trans (Real.sqrt_nonneg _)
    · have hl : (s.lo:ℝ)^2 ≤ x := (by exact_mod_cast h : (s.lo:ℝ)^2 ≤ a.lo).trans hx.1
      nlinarith [Real.sq_sqrt hx0, Real.sqrt_nonneg x]
  · exact (Real.sqrt_le_iff).2 ⟨by exact_mod_cast ok.2.2.1,
      hx.2.trans (by exact_mod_cast ok.2.2.2)⟩

theorem reciprocal {a s : Box} {x : ℝ} (hx : a.Holds x)
    (ok : Quad.Away a ∧ s.lo ≤ a.hi⁻¹ ∧ a.lo⁻¹ ≤ s.hi) : s.Holds x⁻¹ := by
  apply narrow (a:=⟨a.hi⁻¹,a.lo⁻¹⟩) _ ok.2
  simp only [Holds, Rat.cast_inv]
  rcases ok.1 with hp|hn
  · have p : (0:ℝ)<a.lo := by exact_mod_cast hp
    exact ⟨inv_anti₀ (p.trans_le hx.1) hx.2,inv_anti₀ p hx.1⟩
  · have p : (a.hi:ℝ)<0 := by exact_mod_cast hn
    exact ⟨(inv_le_inv_of_neg p (hx.2.trans_lt p)).2 hx.2,
      (inv_le_inv_of_neg (hx.2.trans_lt p) (hx.1.trans_lt (hx.2.trans_lt p))).2 hx.1⟩

theorem negativePower {a s : Box} {x : ℝ} (n : ℕ) (hx : a.Holds (x^n))
    (ok : Quad.Away a ∧ s.lo ≤ a.hi⁻¹ ∧ a.lo⁻¹ ≤ s.hi) : s.Holds (x^(-(n:ℤ))) := by
  simpa only [zpow_neg, zpow_natCast] using reciprocal hx ok

theorem divide {a b s : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y)
    (ok : Quad.Away b ∧ MulOK a ⟨b.hi⁻¹,b.lo⁻¹⟩ s) : s.Holds (x/y) := by
  simpa only [div_eq_mul_inv] using holds_mul hx (reciprocal hy ⟨ok.1,le_rfl,le_rfl⟩) ok.2

theorem negative {a s : Box} {x : ℝ} (hx : a.Holds x)
    (ok : s.lo ≤ -a.hi ∧ -a.lo ≤ s.hi) : s.Holds (-x) :=
  ⟨(by exact_mod_cast ok.1 : (s.lo:ℝ) ≤ -a.hi).trans (neg_le_neg hx.2),
  (neg_le_neg hx.1).trans (by exact_mod_cast ok.2)⟩

theorem minimum {a b s : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y)
    (ok : s.lo ≤ min a.lo b.lo ∧ min a.hi b.hi ≤ s.hi) : s.Holds (min x y) :=
  ⟨(by exact_mod_cast ok.1 : (s.lo:ℝ) ≤ min (a.lo:ℝ) b.lo).trans (min_le_min hx.1 hy.1),
   (min_le_min hx.2 hy.2).trans (by exact_mod_cast ok.2)⟩

theorem maximum {a b s : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y)
    (ok : s.lo ≤ max a.lo b.lo ∧ max a.hi b.hi ≤ s.hi) : s.Holds (max x y) :=
  ⟨(by exact_mod_cast ok.1 : (s.lo:ℝ) ≤ max (a.lo:ℝ) b.lo).trans (max_le_max hx.1 hy.1),
   (max_le_max hx.2 hy.2).trans (by exact_mod_cast ok.2)⟩

end Intval2Lean.Box

namespace Intval2Lean.Quad

abbrev MapCert {m n} (f : ℝ → ℝ) (a s : Boxes m n) :=
  ∀ i j x, (a i j).Holds x → (s i j).Holds (f x)

theorem map_join {u v w z} {f} {a e : Boxes u w} {b g : Boxes u z}
    {c h : Boxes v w} {d k : Boxes v z} (pa : MapCert f a e) (pb : MapCert f b g)
    (pc : MapCert f c h) (pd : MapCert f d k) : MapCert f (join a b c d) (join e g h k) := by
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp only [join,Matrix.submatrix_apply,Equiv.symm_apply_apply,
    Matrix.fromBlocks] <;> first | apply pa | apply pb | apply pc | apply pd

end Intval2Lean.Quad
