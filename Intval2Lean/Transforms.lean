import Intval2Lean.Residual
import Intval2Lean.Elementary

namespace Intval2Lean.Quad

theorem transpose_join {u v w z} {a : Boxes u w} {b : Boxes u z} {c : Boxes v w} {d : Boxes v z} :
    (join a b c d).transpose = join a.transpose c.transpose b.transpose d.transpose := by
  ext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [join,Matrix.transpose_apply,Matrix.submatrix_apply,Matrix.fromBlocks]

theorem transpose_node {u v w z} {a : Boxes u w} {b : Boxes u z} {c : Boxes v w} {d : Boxes v z}
    {at' bt ct dt} (ha : a.transpose = at') (hb : b.transpose = bt)
    (hc : c.transpose = ct) (hd : d.transpose = dt) :
    (join a b c d).transpose = join at' ct bt dt := by rw [transpose_join,ha,hb,hc,hd]

theorem transpose_mem {m n} {a : Boxes m n} {A : Reals m n} (h : Encloses a A) :
    Encloses a.transpose A.transpose := fun i j => h j i

theorem solve_via_transpose {m n} {p : Boxes m n} {q : Boxes n n} {s : Boxes m n}
    (cert : ∀ (F : Family p) (K : Family q), K.val.det ≠ 0 ∧ Encloses s (F.val * K.val⁻¹))
    (K : Family q.transpose) (F : Family p.transpose) :
    K.val.det ≠ 0 ∧ Encloses s.transpose (K.val⁻¹ * F.val) ∧
      ∀ X : Reals n m, K.val * X = F.val ↔ X = K.val⁻¹ * F.val := by
  obtain ⟨hd,hs⟩ := cert ⟨F.val.transpose,transpose_mem F.property⟩ ⟨K.val.transpose,transpose_mem K.property⟩
  have k : K.val.det ≠ 0 := by simpa using hd
  refine ⟨k,?_,fun X => ⟨fun e => ?_,fun e => ?_⟩⟩
  · simpa [Matrix.transpose_mul,← Matrix.transpose_nonsing_inv] using transpose_mem hs
  · rw [← e, ← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr k), Matrix.one_mul]
  · rw [e, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr k)]

theorem inverse_via_quotient {n} {p q s : Boxes n n} (hi : Encloses p 1)
    (cert : ∀ (F : Family p) (K : Family q), K.val.det ≠ 0 ∧ Encloses s (F.val * K.val⁻¹))
    (K : Family q) : K.val.det ≠ 0 ∧ Encloses s K.val⁻¹ := by
  simpa using cert ⟨1,hi⟩ K

end Intval2Lean.Quad
