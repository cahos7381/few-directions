/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AnglePower

/-!
# Short persistent pairs in an interval of the allowable sequence
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Rank.Projection Angles
variable {P U V : Finset ℂ} {L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool}


/-- A pair of wires can change order at most once. -/
theorem either_end (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hy : y ∈ P)
    (hi : i ≤ t) (hj : t ≤ j) (h : place P t x < place P t y) :
    place P i x < place P i y ∨ place P j x < place P j y := by
  rw [SpanCount.order hc hx hy, SpanCount.order hc hx hy]
  rcases (SpanCount.order hc hx hy).mp h with ⟨hr,ht⟩|⟨hr,ht⟩
  · exact Or.inl (Or.inl ⟨hr,hi.trans ht⟩)
  exact Or.inr (Or.inr ⟨hr,ht.trans_le hj⟩)

theorem through (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hy : y ∈ P)
    (hi : i ≤ t) (hj : t ≤ j) (h₁ : place P i x < place P i y)
    (h₂ : place P j x < place P j y) : place P t x < place P t y := by
  by_contra! h
  have hn : place P t y ≠ place P t x :=
    fun he => h₁.ne (congrArg _ (SpanCount.order_inj hc _ hy hx he).symm)
  exact (either_end hc hy hx hi hj (h.lt_of_ne hn)).elim h₁.not_gt h₂.not_gt

/-- Flipping the sign allows one argument for both sides of the order. -/
def position (P : Finset ℂ) (t : ℕ) (up : Bool) (x : ℂ) : ℤ :=
  if up then place P t x else -place P t x

theorem either_end' (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hy : y ∈ P)
    (hi : i ≤ t) (hj : t ≤ j) (h : position P t up x < position P t up y) :
    position P i up x < position P i up y ∨ position P j up x < position P j up y := by
  cases up <;> simp only [position, Bool.false_eq_true, ite_true, ite_false, neg_lt_neg_iff] at h ⊢
  · exact either_end hc hy hx hi hj h
  exact either_end hc hx hy hi hj h

theorem position_inj (hc : Rank.Projection.Clean P) (t : ℕ) (up : Bool) :
    Set.InjOn (position P t up) ↑P := by
  intro x hx y hy he
  apply SpanCount.order_inj hc t hx hy
  cases up <;> simpa [position] using he

def beyond (P U : Finset ℂ) (t : ℕ) (up : Bool) (x : ℂ) :=
  U.filter fun z => position P t up x < position P t up z

def outermost (P U : Finset ℂ) (L t : ℕ) (up : Bool) :=
  U.filter fun x => (beyond P U t up x).card ≤ L

theorem outermost_size (hc : Rank.Projection.Clean P) (hu : U ⊆ P) :
    (outermost P U L t up).card ≤ L+1 := by
  rcases (outermost P U L t up).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨x,hx,hm⟩ := exists_min_image _ (position P t up) h
  obtain ⟨hx',hx''⟩ := mem_filter.mp hx
  have hs : outermost P U L t up ⊆ insert x (beyond P U t up x) := by
    intro y hy
    have hy' := (mem_filter.mp hy).1
    rcases eq_or_ne y x with he|he
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert_of_mem (mem_filter.mpr ⟨hy',(hm y hy).lt_of_ne fun he' =>
      he ((position_inj hc t up (hu hx') (hu hy') he').symm)⟩)
  exact (card_le_card hs).trans ((card_insert_le ..).trans (Nat.add_le_add_right hx'' 1))

theorem outermost_mid (hc : Rank.Projection.Clean P) (hu : U ⊆ P) (hi : i ≤ t)
    (hj : t ≤ j) (h₁ : x ∈ outermost P U L i up) (h₂ : x ∈ outermost P U L j up) :
    x ∈ outermost P U (2*L) t up := by
  obtain ⟨hx,h₁⟩ := mem_filter.mp h₁
  have hs : beyond P U t up x ⊆ beyond P U i up x ∪ beyond P U j up x := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    rcases either_end' hc (hu hx) (hu hz) hi hj hz' with he|he
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hz,he⟩)
  refine mem_filter.mpr ⟨hx,(card_le_card hs).trans ((card_union_le ..).trans ?_)⟩
  rw [two_mul]
  exact Nat.add_le_add h₁ (mem_filter.mp h₂).2

def first (P U : Finset ℂ) (L : ℕ) (up : Bool) (x : ℂ) :=
  if h : ∃ t, x ∈ outermost P U L t up then Nat.find h else 0

theorem first_le (h : x ∈ outermost P U L t up) :
    first P U L up x ≤ t ∧ x ∈ outermost P U L (first P U L up x) up := by
  have he : ∃ j, x ∈ outermost P U L j up := ⟨t,h⟩
  rw [first,dite_eq_left he]
  exact ⟨Nat.find_min' he h,Nat.find_spec he⟩

/-- Assign a visible pair to whichever of the two particles first reaches the
outer layers of its side later. Its partner then belongs to the first 2L layers. -/
theorem point_at_entry (hc : Rank.Projection.Clean P) (hu : U ⊆ P) (hv : V ⊆ P)
    (h₁ : x ∈ outermost P U L t true) (h₂ : y ∈ outermost P V L t false) :
    y ∈ outermost P V (2*L) (first P U L true x) false ∨
    x ∈ outermost P U (2*L) (first P V L false y) true := by
  obtain ⟨ha,ha'⟩ := first_le h₁
  obtain ⟨hb,hb'⟩ := first_le h₂
  rcases le_total (first P V L false y) (first P U L true x) with h|h
  · exact Or.inl (outermost_mid hc hv h ha hb' h₂)
  exact Or.inr (outermost_mid hc hu h hb ha' h₁)

end Directions.BandGap.Lift.Shelves
