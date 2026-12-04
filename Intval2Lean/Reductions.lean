import Intval2Lean.Elementary
import Mathlib.LinearAlgebra.Matrix.Trace

namespace Intval2Lean.Quad

def ones {m n : ℕ} : Reals m n := fun _ _ => 1
theorem ones_mem {m n : ℕ} : Encloses (fill ⟨1,1⟩) (ones : Reals m n) :=
  fun _ _ => ⟨by simp [ones,fill], by simp [ones,fill]⟩

noncomputable def maxEntry {m n : ℕ} [NeZero m] [NeZero n] (A : Reals m n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun ij : Fin m × Fin n => A ij.1 ij.2)

noncomputable def minEntry {m n : ℕ} [NeZero m] [NeZero n] (A : Reals m n) : ℝ :=
  -maxEntry (A.map (-·))

theorem maxEntry_mem {m n : ℕ} [NeZero m] [NeZero n] {p : Boxes m n} {A : Reals m n}
    {s t : Box} (h : Encloses p A) (cap : Included p (fill t)) (i : Fin m) (j : Fin n)
    (ok : s.lo ≤ (p i j).lo ∧ t.hi ≤ s.hi) : s.Holds (maxEntry A) := by
  have hl : (s.lo:ℝ) ≤ A i j := (by exact_mod_cast ok.1 : (s.lo:ℝ) ≤ (p i j).lo).trans (h i j).1
  exact ⟨hl.trans (Finset.le_sup' (f:=fun ij : Fin m × Fin n => A ij.1 ij.2) (b:=(i,j)) (by simp)),
    Finset.sup'_le _ _ fun ij _ => ((cap _ h ij.1 ij.2).2 : A ij.1 ij.2 ≤ t.hi).trans (by exact_mod_cast ok.2)⟩

abbrev absEntries {m n} (A : Reals m n) : Reals m n := fun i j => |A i j|
abbrev sqEntries {m n} (A : Reals m n) : Reals m n := fun i j => (A i j)^2
noncomputable def oneNorm {m n : ℕ} [NeZero n] (A : Reals m n) : ℝ :=
  maxEntry (fun (_ : Fin 1) j => ∑ i, |A i j|)
noncomputable def infinityNorm {m n : ℕ} [NeZero m] (A : Reals m n) : ℝ :=
  maxEntry (fun i (_ : Fin 1) => ∑ j, |A i j|)
noncomputable def frobenius {m n : ℕ} (A : Reals m n) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A i j)^2)

theorem row_sums {m n : ℕ} (A : Reals m n) :
    A * (ones : Reals n 1) = fun i _ => ∑ j, A i j := by ext; simp [Matrix.mul_apply,ones]
theorem col_sums {m n : ℕ} (A : Reals m n) :
    (ones : Reals 1 m) * A = fun _ j => ∑ i, A i j := by ext; simp [Matrix.mul_apply,ones]
theorem total_eq {m n : ℕ} (A : Reals m n) :
    ((ones : Reals 1 m) * (A * (ones : Reals n 1))) 0 0 = ∑ i, ∑ j, A i j := by
  simp [Matrix.mul_apply,ones]

abbrev TraceCert {n : ℕ} (p : Boxes n n) (s : Box) :=
  ∀ A : Reals n n, Encloses p A → s.Holds A.trace
theorem trace_fill (n : ℕ) (a s : Box) (ok : s.lo ≤ n*a.lo ∧ n*a.hi ≤ s.hi) :
    TraceCert (fill (m:=n) (n:=n) a) s := by
  intro A h
  have hl := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h i i).1)
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h i i).2)
  simp only [fill,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl hu
  exact ⟨(by exact_mod_cast ok.1 : (s.lo:ℝ) ≤ n*(a.lo:ℝ)).trans hl,
    hu.trans (by exact_mod_cast ok.2)⟩

theorem trace_join {u v} {a : Boxes u u} {b : Boxes u v} {c : Boxes v u} {d : Boxes v v}
    {x y s : Box} (ha : TraceCert a x) (hd : TraceCert d y) (ok : Box.AddOK x y s) :
    TraceCert (join a b c d) s := by
  intro A h
  obtain ⟨h1,_,_,h4⟩ := holds_parts h
  have e : A.trace = (parts A).tl.trace + (parts A).br.trace := by
    change (∑ i, A i i) = _
    rw [← finSumFinEquiv.sum_comp (fun i => A i i), Fintype.sum_sum_type]
    rfl
  rw [e]
  exact Box.holds_add (ha _ h1) (hd _ h4) ok

end Intval2Lean.Quad
