import Intval2Lean.Elementary

namespace Intval2Lean.Box

def hull (a b : Box) : Box := ⟨min a.lo b.lo,max a.hi b.hi⟩
def meet (a b : Box) : Box := ⟨max a.lo b.lo,min a.hi b.hi⟩
def midpoint (a : Box) : ℚ := (a.lo+a.hi)/2
def diameter (a : Box) : ℚ := a.hi-a.lo
def radius (a : Box) : ℚ := a.diameter/2
def distance (a b : Box) : ℚ := max |a.lo-b.lo| |a.hi-b.hi|

theorem meet_mem (a b : Box) (x : ℝ) : (a.meet b).Holds x ↔ a.Holds x ∧ b.Holds x := by
  simp [meet,Holds]; tauto

theorem hull_mem {a b : Box} {x : ℝ} (h : a.Holds x ∨ b.Holds x) : (a.hull b).Holds x := by
  rcases h with h|h
  · exact narrow h ⟨min_le_left ..,le_max_left ..⟩
  · exact narrow h ⟨min_le_right ..,le_max_right ..⟩

theorem included_iff (a b : Box) (ha : a.lo ≤ a.hi) :
    (∀ x, a.Holds x → b.Holds x) ↔ b.lo ≤ a.lo ∧ a.hi ≤ b.hi := by
  constructor
  · intro h
    have l := (h a.lo (holds_rat ⟨le_rfl,ha⟩)).1
    have u := (h a.hi (holds_rat ⟨ha,le_rfl⟩)).2
    exact ⟨by exact_mod_cast l,by exact_mod_cast u⟩
  · exact fun h _ hx => narrow hx h

theorem disjoint_iff (a b : Box) (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) :
    (¬ ∃ x, a.Holds x ∧ b.Holds x) ↔ (a.hi < b.lo ∨ b.hi < a.lo) := by
  constructor
  · contrapose!
    intro h
    refine ⟨((max a.lo b.lo : ℚ):ℝ),holds_rat ⟨le_max_left ..,max_le ha h.1⟩,
      holds_rat ⟨le_max_right ..,max_le h.2 hb⟩⟩
  · rintro (h|h) ⟨x,hx,hy⟩
    · exact (not_le_of_gt (by exact_mod_cast h : (a.hi:ℝ) < b.lo)) (hy.1.trans hx.2)
    · exact (not_le_of_gt (by exact_mod_cast h : (b.hi:ℝ) < a.lo)) (hx.1.trans hy.2)

theorem bisect_cover (a l r : Box)
    (eq : l = ⟨a.lo,a.midpoint⟩ ∧ r = ⟨a.midpoint,a.hi⟩) (valid : a.lo ≤ a.hi) (x : ℝ) :
    a.Holds x ↔ l.Holds x ∨ r.Holds x := by
  obtain ⟨rfl,rfl⟩ := eq
  have ord : (a.lo:ℝ) ≤ a.hi := by exact_mod_cast valid
  simp only [Holds,midpoint,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
  constructor
  · intro ⟨hl,hu⟩
    rcases le_total x (((a.lo:ℝ)+a.hi)/2) with h|h
    · exact Or.inl ⟨hl,h⟩
    · exact Or.inr ⟨h,hu⟩
  · rintro (⟨hl,hu⟩|⟨hl,hu⟩) <;> constructor <;> linarith

end Intval2Lean.Box
