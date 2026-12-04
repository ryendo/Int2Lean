import Intval2Lean.IndexedSpectrum

namespace Intval2Lean.Indexed
open Matrix Quad
open scoped Matrix

variable {n : ℕ}

abbrev SymmetricFamily (p : Boxes n n) :=
  {A : Reals n n // Encloses p A ∧ A.IsHermitian}

def identityFamily (n : ℕ) : SymmetricFamily (n:=n) (fun i j => if i=j then ⟨1,1⟩ else ⟨0,0⟩) :=
  ⟨1, fun i j => by by_cases h : i=j <;> simp [h, Matrix.one_apply, Box.Holds], Matrix.isHermitian_one⟩

def representative (p : Boxes n n) : Reals n n :=
  fun i j => ((max (p i j).lo (p j i).lo : ℚ) : ℝ)

def checkedMember (p : Boxes n n)
    (ok : ∀ i j, max (p i j).lo (p j i).lo ≤ (p i j).hi) : SymmetricFamily p := by
  let A := representative p
  refine ⟨A, fun i j => ⟨?_, ?_⟩, ?_⟩
  · dsimp [A,representative]; exact_mod_cast le_max_left (p i j).lo (p j i).lo
  · dsimp [A,representative]; exact_mod_cast ok i j
  · ext i j
    change star (A j i) = A i j
    simp [A, representative, max_comm]

theorem inhabited_family (p : Boxes n n)
    (ok : ∀ i j, max (p i j).lo (p j i).lo ≤ (p i j).hi) : Nonempty (SymmetricFamily p) :=
  ⟨checkedMember p ok⟩

def scaleBox (t : ℚ) (b : Box) : Box :=
  ⟨min (t*b.lo) (t*b.hi), max (t*b.lo) (t*b.hi)⟩

theorem scale_mem (t : ℚ) {b : Box} {x : ℝ} (h : b.Holds x) :
    (scaleBox t b).Holds ((t:ℝ)*x) :=
  Box.holds_mul (a:=⟨t,t⟩) ⟨le_rfl,le_rfl⟩ h
    ⟨⟨min_le_left .., le_max_left ..⟩, ⟨min_le_right ..,le_max_right ..⟩,
     ⟨min_le_left ..,le_max_left ..⟩, ⟨min_le_right ..,le_max_right ..⟩⟩

def shiftedBox (p q : Boxes n n) (t : ℚ) (upper : Bool) : Boxes n n := fun i j =>
  let b := scaleBox t (q i j)
  let a := p i j
  if upper then ⟨b.lo-a.hi,b.hi-a.lo⟩ else ⟨a.lo-b.hi,a.hi-b.lo⟩

theorem shift_mem {p q : Boxes n n} (A : SymmetricFamily p) (B : SymmetricFamily q)
    (t : ℚ) (upper : Bool) : Encloses (shiftedBox p q t upper)
      (if upper then (t:ℝ) • B.val - A.val else A.val - (t:ℝ) • B.val) := by
  intro i j
  have s := scale_mem t (B.property.1 i j)
  cases upper
  · exact Box.holds_sub (A.property.1 i j) s ⟨le_rfl,le_rfl⟩
  · exact Box.holds_sub s (A.property.1 i j) ⟨le_rfl,le_rfl⟩

abbrev ResidualOK (p : Boxes n n) (T : Rats n n) (d : Fin n → ℚ) :=
  ∀ i, (∑ j ∈ Finset.univ.erase i, (errorBox (p i j) (gramCenter T d i j)).mag) ≤
      (errorBox (p i i) (gramCenter T d i i)).lo

def InverseOK (T R : Rats n n) := ∀ i j, (T*R) i j = (1 : Rats n n) i j
instance (T R : Rats n n) : Decidable (InverseOK T R) :=
  @Nat.decidableForallFin _ _ (fun i => @Nat.decidableForallFin _ _ (fun j => decEq ((T*R) i j) ((1 : Rats n n) i j)))

theorem unit_factor (T R : Rats n n) (ok : InverseOK T R) :
    IsUnit (realFactor T) := by
  have eq : T * R = 1 := Matrix.ext ok
  have cast := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) eq
  have eq' : realFactor T * realFactor R = 1 := by
    rw [map_mul,map_one] at cast
    have maps (X : Rats n n) : (Rat.castHom ℝ).mapMatrix X = realFactor X := by ext i j; rfl
    simpa only [maps] using cast
  exact isUnit_of_mul_isUnit_left (eq'.symm ▸ isUnit_one)

/-- An exact one-sided bound on the inertia of every symmetric matrix in the family. -/
theorem count_le {p : Boxes n n} {A : Reals n n} (ha : Encloses p A) (symm : A.IsHermitian)
    (T R : Rats n n) (d : Fin n → ℚ) (budget : ℕ)
    (inverse : InverseOK T R) (res : ResidualOK p T d)
    (count : (Finset.univ.filter (fun i => d i < 0)).card ≤ budget) : negIndex A ≤ budget := by
  have h := neg_le_of_psd (residual_psd T d res ha symm)
  change negIndex A ≤ negIndex (congruence (diagonal fun i => (d i:ℝ)) (realFactor T)) at h
  rw [neg_congruence _ _ (unit_factor T R inverse), neg_diagonal] at h
  have seteq : {i | (d i:ℝ) < 0} = ↑(Finset.univ.filter fun i => d i < 0) := by
    ext i; simp
  rw [seteq,Set.ncard_coe_finset] at h
  exact h.trans count

theorem positive_mass {p : Boxes n n} (B : SymmetricFamily p) (T R : Rats n n) (d : Fin n → ℚ)
    (inverse : InverseOK T R) (res : ResidualOK p T d)
    (pos : ∀ i, 0 < d i) : B.val.PosDef := by
  have hd : (diagonal fun i => (d i:ℝ)).PosDef := PosDef.diagonal (fun i => by exact_mod_cast pos i)
  have hc : (signedGram T d).PosDef :=
    hd.conjTranspose_mul_mul_same ((Matrix.mulVec_injective_iff_isUnit).mpr (unit_factor T R inverse))
  have he := residual_psd T d res B.property.1 B.property.2
  simpa using hc.posSemidef_add he

end Intval2Lean.Indexed
