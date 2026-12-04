import Intval2Lean.Range
import Intval2Lean.Labels

namespace Intval2Lean.SparseSpectrum

structure Term where
  offset : ℤ
  box : Box
  cap : ℚ
def Term.OK (t : Term) := t.box.lo ≤ t.box.hi ∧ t.box.BoundedBy t.cap ∧ 0 ≤ t.cap
instance (t : Term) : Decidable t.OK := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def lookup : List Term → ℤ → Box
  | [], _ => ⟨0,0⟩
  | t::ts, d => if d=t.offset then t.box else lookup ts d

def weight : List Term → ℤ → ℝ
  | [], _ => 0
  | t::ts, d => (if d=t.offset then (t.cap:ℝ) else 0) + weight ts d

def total : List Term → ℚ
  | [] => 0
  | t::ts => t.cap + total ts

private theorem weight_nonneg {ts : List Term} (ok : ∀ t ∈ ts, t.OK) (d : ℤ) : 0 ≤ weight ts d := by
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih =>
    have hn : (0:ℝ) ≤ t.cap := by exact_mod_cast (ok t (by simp)).2.2
    exact add_nonneg (by split <;> simp_all) (ih (fun k hk => ok k (by simp [hk])))

private theorem lookup_bound {ts : List Term} (ok : ∀ t ∈ ts, t.OK) (d : ℤ) {x : ℝ}
    (h : (lookup ts d).Holds x) : |x| ≤ weight ts d := by
  induction ts with
  | nil => exact abs_le.mpr ⟨by simpa [lookup,weight] using h.1, by simpa [lookup,weight] using h.2⟩
  | cons t ts ih =>
    have tailOK : ∀ k ∈ ts, k.OK := fun k hk => ok k (by simp [hk])
    by_cases eq : d=t.offset
    · have hit : t.box.Holds x := by simpa [lookup,eq] using h
      have bound := (ok t (by simp)).2.1
      have hx : |x| ≤ (t.cap:ℝ) := abs_le.mpr ⟨(by exact_mod_cast bound.1 : -(t.cap:ℝ) ≤ t.box.lo).trans hit.1,
        hit.2.trans (by exact_mod_cast bound.2)⟩
      simpa [weight,eq] using hx.trans (le_add_of_nonneg_right (weight_nonneg tailOK d))
    · simpa [weight,eq] using ih tailOK (by simpa [lookup,eq] using h)

private theorem sum_weight {n} (i : Fin n) (ts : List Term) (ok : ∀ t ∈ ts, t.OK) :
    (∑ j ∈ Finset.univ.erase i, weight ts ((j.val:ℤ)-i.val)) ≤ (total ts:ℝ) := by
  induction ts with
  | nil => simp [weight,total]
  | cons t ts ih =>
    simp only [weight, Finset.sum_add_distrib, total, Rat.cast_add]
    apply add_le_add _ (ih (fun k hk => ok k (by simp [hk])))
    by_cases ex : ∃ j : Fin n, j ∈ Finset.univ.erase i ∧ (j.val:ℤ)-i.val=t.offset
    · obtain ⟨j,hj,eq⟩ := ex
      rw [Finset.sum_eq_single j]
      · simp [eq]
      · intro k _ hkj
        have ne : (k.val:ℤ)-i.val ≠ t.offset := fun hk => hkj (Fin.ext (by omega))
        simp [ne]
      · simp [hj]
    · rw [Finset.sum_eq_zero fun j hj => if_neg (fun he => ex ⟨j,hj,he⟩)]
      exact_mod_cast (ok t (by simp)).2.2

structure Row where
  diag : Box
  terms : List Term
  output : Box

def Row.OK (r : Row) := r.diag.lo ≤ r.diag.hi ∧ (∀ t ∈ r.terms, t.OK) ∧
  r.output.lo ≤ r.diag.lo - total r.terms ∧ r.diag.hi + total r.terms ≤ r.output.hi
instance (r : Row) : Decidable r.OK := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
structure CheckedRow extends Row where
  checked : toRow.OK

/-- Offsets may change independently in each row without changing its numerical evidence. -/
def moveTerms : List Term → (Nat → ℤ) → List Term
  | [], _ => []
  | t::ts, f => {t with offset := f 0} :: moveTerms ts (fun k => f (k+1))

private theorem move_total (ts : List Term) (f : Nat → ℤ) : total (moveTerms ts f) = total ts := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih => simp [moveTerms,total,ih]

private theorem move_ok (ts : List Term) (f : Nat → ℤ) (h : ∀ t ∈ ts, t.OK) :
    ∀ t ∈ moveTerms ts f, t.OK := by
  induction ts generalizing f with
  | nil => simp [moveTerms]
  | cons t ts ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact h t (by simp)
    · exact ih _ (fun z hz => h z (by simp [hz])) _ hk

def relocate (r : CheckedRow) (f : Nat → ℤ) : CheckedRow :=
  ⟨⟨r.diag,moveTerms r.terms f,r.output⟩, r.checked.1, move_ok _ _ r.checked.2.1,
    by simpa only [move_total] using r.checked.2.2⟩

def model {n} (rows : Fin n → CheckedRow) : Boxes n n := fun i j =>
  if j=i then (rows i).diag else lookup (rows i).terms ((j.val:ℤ)-i.val)

theorem valid {n} (rows : Fin n → CheckedRow) : Valid (model rows) := by
  intro i j
  by_cases eq : j=i
  · simpa [model,eq] using (rows i).checked.1
  · simp only [model,if_neg eq]
    suffices aux : ∀ (ts : List Term), (∀ t ∈ ts, t.OK) →
        (lookup ts ((j.val:ℤ)-i.val)).lo ≤ (lookup ts ((j.val:ℤ)-i.val)).hi from
      aux _ (rows i).checked.2.1
    intro ts
    induction ts with
    | nil => simp [lookup]
    | cons t ts ih =>
      intro ok
      simp only [lookup]
      split
      · exact (ok t (by simp)).1
      · exact ih (fun k hk => ok k (by simp [hk]))

theorem enclosed {n} (rows : Fin n → CheckedRow) (A : Family (model rows)) (x : ℝ)
    (hx : Module.End.HasEigenvalue A.val.toLin' x) : ∃ i, (rows i).output.Holds x := by
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball hx
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hi
  let r := rows i
  have hd : r.diag.Holds (A.val i i) := by simpa [r,model] using A.property i i
  have bound : ∑ j ∈ Finset.univ.erase i, ‖A.val i j‖ ≤ (total r.terms:ℝ) := by
    refine (Finset.sum_le_sum fun j hj => ?_).trans (sum_weight i r.terms r.checked.2.1)
    rw [Real.norm_eq_abs]
    apply lookup_bound r.checked.2.1
    simpa [model, (Finset.mem_erase.mp hj).1,r] using A.property i j
  have lo : (r.output.lo:ℝ) ≤ (r.diag.lo:ℝ) - (total r.terms:ℝ) := by exact_mod_cast r.checked.2.2.1
  have up : (r.diag.hi:ℝ) + (total r.terms:ℝ) ≤ r.output.hi := by exact_mod_cast r.checked.2.2.2
  exact ⟨i,by change r.output.Holds x; constructor <;> linarith [hd.1,hd.2,hi.1,hi.2]⟩

end Intval2Lean.SparseSpectrum
