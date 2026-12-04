import Intval2Lean.Norms

namespace Intval2Lean.Quad

abbrev TotalCert {m n} (f : ℝ → ℝ) (p : Boxes m n) (s : Box) :=
  ∀ (A : Reals m n), Encloses p A → s.Holds (∑ i, ∑ j, f (A i j))

theorem total_fill {m n : ℕ} {f : ℝ → ℝ} (a t s : Box) (ht : ∀ x, a.Holds x → t.Holds (f x))
    (ok : s.lo ≤ (m:ℚ)*n*t.lo ∧ (m:ℚ)*n*t.hi ≤ s.hi) : TotalCert (m:=m) (n:=n) f (fill a) s := by
  intro A ha
  have l := Finset.sum_le_sum (s:=Finset.univ) fun i _ => Finset.sum_le_sum (s:=Finset.univ) fun j _ => (ht _ (ha i j)).1
  have u := Finset.sum_le_sum (s:=Finset.univ) fun i _ => Finset.sum_le_sum (s:=Finset.univ) fun j _ => (ht _ (ha i j)).2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at l u
  exact ⟨(by exact_mod_cast ok.1 : (s.lo:ℝ) ≤ (m:ℝ)*n*t.lo).trans l,u.trans (by exact_mod_cast ok.2)⟩

theorem total_join {u v w z} {f : ℝ → ℝ} {a : Boxes u w} {b : Boxes u z} {c : Boxes v w} {d : Boxes v z}
    {α β γ δ s : Box} (ha : TotalCert f a α) (hb : TotalCert f b β)
    (hc : TotalCert f c γ) (hd : TotalCert f d δ)
    (ok : s.lo ≤ α.lo+β.lo+γ.lo+δ.lo ∧ α.hi+β.hi+γ.hi+δ.hi ≤ s.hi) :
    TotalCert f (join a b c d) s := by
  intro A h
  obtain ⟨pa,pb,pc,pd⟩ := holds_parts h
  have h₁ := ha _ pa
  have h₂ := hb _ pb
  have h₃ := hc _ pc
  have h₄ := hd _ pd
  have splitSum {k l} (g : Fin (k+l) → ℝ) : ∑ i, g i =
      (∑ i : Fin k, g (finSumFinEquiv (.inl i))) + ∑ i : Fin l, g (finSumFinEquiv (.inr i)) := by
    rw [← finSumFinEquiv.sum_comp g, Fintype.sum_sum_type]
  rw [splitSum (fun i => ∑ j, f (A i j))]
  simp_rw [splitSum (k:=w) (l:=z) (fun j => f (A _ j)),Finset.sum_add_distrib]
  unfold Box.Holds
  have l : (s.lo:ℝ) ≤ (α.lo:ℝ)+β.lo+γ.lo+δ.lo := by exact_mod_cast ok.1
  have r : (α.hi:ℝ)+β.hi+γ.hi+δ.hi ≤ s.hi := by exact_mod_cast ok.2
  simp [parts,Box.Holds] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith only [l,r,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]

end Intval2Lean.Quad
