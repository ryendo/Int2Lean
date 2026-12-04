import Intval2Lean.Matrix
import Mathlib.Logic.Equiv.Fin.Basic

namespace Intval2Lean.TiledProduct

/-- Position within one period, with the tile index varying fastest. -/
def position {copies period : ℕ} (i : Fin (copies * period)) : Fin period :=
  (finProdFinEquiv.symm i).2

def repeatBoxes {m n : ℕ} (rows cols : ℕ) (tile : Boxes m n) :
    Boxes (rows * m) (cols * n) := fun i j => tile (position i) (position j)

theorem valid {m n rows cols} {tile : Boxes m n} (h : Valid tile) :
    Valid (repeatBoxes rows cols tile) := fun i j => h (position i) (position j)

private theorem sum_period {n : ℕ} (copies : ℕ) (f : Fin n → ℚ) :
    ∑ k : Fin (copies * n), f (position k) = copies * ∑ j, f j := by
  classical
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin copies × Fin n ≃ Fin (copies * n))]
  simp [position, Fintype.sum_prod_type]

/-- Each occurrence of an input interval may contain a different real entry. -/
theorem enclosed {m n p rows inner cols : ℕ} {a : Boxes m n} {b : Boxes n p} {c : Boxes m p}
    (t : Terms m n p) (ok : ∀ i j, (∀ k, Box.MulOK (a i k) (b k j) (t i j k)) ∧
      (c i j).lo ≤ inner * ∑ k, (t i j k).lo ∧ inner * ∑ k, (t i j k).hi ≤ (c i j).hi)
    (X : Family (repeatBoxes rows inner a)) (Y : Family (repeatBoxes inner cols b)) :
    Encloses (repeatBoxes rows cols c) (X.val * Y.val) := by
  apply enclosed_mul (fun i j k => t (position i) (position j) (position k)) _ X Y
  intro i j
  obtain ⟨prod, lo, hi⟩ := ok (position i) (position j)
  exact ⟨fun k => prod (position k),
    lo.trans_eq (sum_period inner (fun k => (t (position i) (position j) k).lo)).symm,
    (sum_period inner (fun k => (t (position i) (position j) k).hi)).trans_le hi⟩

end Intval2Lean.TiledProduct
