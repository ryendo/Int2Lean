import Intval2Lean.Matrix
import Intval2Lean.HexData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Intval2Lean.CenterRadius

/-- Rational center and radius for each entry of an input box. -/
structure Cover {m n} (a : Boxes m n) where
  center : Rats m n
  radius : Rats m n
  lower : ∀ i j, center i j - radius i j ≤ (a i j).lo
  upper : ∀ i j, (a i j).hi ≤ center i j + radius i j

def productBox {m n p} {a : Boxes m n} {b : Boxes n p}
    (s : Cover a) (t : Cover b) : Boxes m p :=
  let c := s.center * t.center
  let r := (s.center.map abs) * t.radius + s.radius * (t.center.map abs) + s.radius * t.radius
  fun i j => ⟨c i j - r i j, c i j + r i j⟩

private theorem deviation {m n} {a : Boxes m n} (s : Cover a) (X : Family a) (i j) :
    |X.val i j - (s.center i j : ℝ)| ≤ (s.radius i j : ℝ) := by
  have hl : (s.center i j : ℝ) - s.radius i j ≤ (a i j).lo := by exact_mod_cast s.lower i j
  have hu : ((a i j).hi : ℝ) ≤ s.center i j + s.radius i j := by exact_mod_cast s.upper i j
  obtain ⟨hx, hy⟩ := X.property i j
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem scalar_error {x y c d u v : ℝ}
    (hx : |x-c| ≤ u) (hy : |y-d| ≤ v) :
    |x*y-c*d| ≤ |c| *v + u*|d| + u*v := by
  rw [show x*y-c*d = c*(y-d) + (x-c)*d + (x-c)*(y-d) by ring]
  calc
    _ ≤ (|c*(y-d)| + |(x-c)*d|) + |(x-c)*(y-d)| :=
      (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ _ := by
      simp only [abs_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hx (abs_nonneg _)))
        (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

/-- The products in the conclusion can stay unevaluated in a concrete certificate. -/
theorem enclosed {m n p} {a : Boxes m n} {b : Boxes n p}
    (s : Cover a) (t : Cover b) (X : Family a) (Y : Family b) :
    Encloses (productBox s t) (X.val * Y.val) := by
  intro i j
  have err := (Finset.abs_sum_le_sum_abs (fun k : Fin n =>
    X.val i k * Y.val k j - (s.center i k : ℝ) * (t.center k j : ℝ)) Finset.univ).trans
    (Finset.sum_le_sum (fun k _ => scalar_error (deviation s X i k) (deviation t Y k j)))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, abs_le] at err
  dsimp [productBox, Box.Holds, Matrix.mul_apply, Matrix.map_apply]
  push_cast
  constructor <;> linarith [err.1,err.2]

/-- Replay against a concrete outer box, given independently proved entrywise containment. -/
theorem enclosed_in {m n p} {a : Boxes m n} {b : Boxes n p} (s : Cover a) (t : Cover b)
    (c : Boxes m p) (hc : ∀ i j, (c i j).lo ≤ (productBox s t i j).lo ∧
      (productBox s t i j).hi ≤ (c i j).hi) (X : Family a) (Y : Family b) :
    Encloses c (X.val * Y.val) := by
  intro i j
  obtain ⟨h,g⟩ := enclosed s t X Y i j
  exact ⟨(by exact_mod_cast (hc i j).1 : ((c i j).lo:ℝ) ≤ _).trans h,
    g.trans (by exact_mod_cast (hc i j).2)⟩

def midpoint {m n} (a : Boxes m n) : Cover a where
  center := fun i j => ((a i j).lo + (a i j).hi)/2
  radius := fun i j => ((a i j).hi - (a i j).lo)/2
  lower := by intro i j; linarith
  upper := by intro i j; linarith

/-- A producer may choose arbitrary centers. The larger endpoint distance covers the box. -/
def around {m n} (a : Boxes m n) (c : Rats m n) : Cover a where
  center := c
  radius := fun i j => max (c i j - (a i j).lo) ((a i j).hi - c i j)
  lower := by intro i j; linarith [le_max_left (c i j - (a i j).lo) ((a i j).hi - c i j)]
  upper := by intro i j; linarith [le_max_right (c i j - (a i j).lo) ((a i j).hi - c i j)]

/-- Two deterministic upper bounds for one inner-index block in a nonnegative
residual product. The producer may supply independently proved maxima. -/
theorem block_dot_le {ι : Type*} (K : Finset ι) (p q : ι → ℚ) (u v : ℚ)
    (hp : ∀ k ∈ K, 0 ≤ p k ∧ p k ≤ u) (hq : ∀ k ∈ K, 0 ≤ q k ∧ q k ≤ v) :
    ∑ k ∈ K, p k * q k ≤ min ((∑ k ∈ K, p k)*v) (u*(∑ k ∈ K, q k)) := by
  apply le_min
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hq k hk).2 (hp k hk).1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hp k hk).2 (hq k hk).1

/-- Read an unsigned fixed-width hexadecimal field, most significant nibble first. -/
def word (s : String) (start digits : ℕ) : ℕ := Id.run do
  let mut value := 0
  for k in [:digits] do
    let c := (String.Pos.Raw.get s ⟨start+k⟩).toNat
    value := value*16 + (if c ≤ 57 then c-48 else c-87)
  return value

/-- Interpret the sign, fraction and biased exponent of a finite IEEE binary64 word exactly. -/
def binary64 (v : ℕ) : ℚ :=
  let e := (v >>> 52) % 2048
  let f : ℕ := v % 2^52
  let mantissa : ℚ := if e = 0 then f else 2^52 + f
  let value := mantissa * (2 : ℚ)^((max e 1 : ℤ) - 1075)
  if v.testBit 63 then -value else value

/-- Every ASCII byte is one digit. A finite binary64 word fits in ten digits. -/
def word7 (s : String) (start digits : ℕ) : ℕ := Id.run do
  let mut value := 0
  for k in [:digits] do
    value := value*128 + (String.Pos.Raw.get s ⟨start+k⟩).toNat
  return value

structure Data (m n : ℕ) where
  /-- Two row-major fields per interval. External IEEE inputs must be finite. -/
  payload : String
  digits : ℕ
  decode : ℕ → ℚ
  read : String → ℕ → ℕ → ℕ := word

def Data.cell {m n} (d : Data m n) (index : ℕ) : Box :=
  let base := 2*index*d.digits
  let x := d.decode (d.read d.payload base d.digits)
  let y := d.decode (d.read d.payload (base+d.digits) d.digits)
  ⟨min x y, max x y⟩

def Data.boxes {m n} (d : Data m n) : Boxes m n := fun i j => d.cell (i.val*n+j.val)

theorem Data.valid {m n} (d : Data m n) : Valid d.boxes :=
  fun _ _ => (min_le_left ..).trans (le_max_left ..)

/-- Row groups share a height. The last group can contain fewer rows. -/
def grouped (m n height : ℕ) (parts : Array (Data height n)) : Boxes m n := fun i j =>
  let d := parts[i.val/height]?.getD ⟨"",0,fun _ => 0,word7⟩
  d.cell ((i.val%height)*n+j.val)

theorem grouped_valid (m n h : ℕ) (parts : Array (Data h n)) : Valid (grouped m n h parts) :=
  fun _ _ => (min_le_left ..).trans (le_max_left ..)

/-- Two exact integer-grid endpoints per cell, both with the same signed offset. -/
def grid (offset denominator : ℕ) (v : ℕ) : ℚ := ((v : ℚ) - offset) / denominator

/-- Regional dyadic quantization with signed exponents supplied by the producer. -/
structure Scales where
  rows : ℕ
  cols : ℕ
  stride : ℕ
  digits : ℕ
  offset : ℕ
  payload : String

def quantized {m n} (a : Boxes m n) (g : Scales) : Cover a := around a fun i j =>
  let tile := (i.val/g.rows)*g.stride + j.val/g.cols
  let e : ℤ := (word g.payload (tile*g.digits) g.digits : ℤ) - g.offset
  let step := (2 : ℚ)^e
  let mid := ((a i j).lo + (a i j).hi)/2
  (mid / step + 1/2).floor * step

end Intval2Lean.CenterRadius
