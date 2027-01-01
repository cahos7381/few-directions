/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShelfList

/-!
# The middle wire inherits both bounds on the contact label
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Rank.Projection Angles
variable {P U V : Finset ℂ} {L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool}


/-- The wire z lies strictly on one side of x throughout the angular interval. -/
def Aside (P : Finset ℂ) (a b : ℕ) (up : Bool) (x z : ℂ) : Prop :=
  position P a up x < position P a up z ∧ position P b up x < position P b up z

theorem Aside.ne (h : Aside P a b up x z) : x ≠ z :=
  fun he => h.1.ne (congrArg _ he)

theorem Aside.within (h : Aside P i j up x z) (hc : Rank.Projection.Clean P)
    (hx : x ∈ P) (hz : z ∈ P) (hi : i ≤ t) (hj : t ≤ j) :
    position P t up x < position P t up z := by
  by_contra! hn
  have hh := hn.lt_of_ne fun he => h.ne ((position_inj hc t up hz hx he).symm)
  exact (either_end' hc hz hx hi hj hh).elim h.1.not_gt h.2.not_gt

theorem Aside.sub (h : Aside P i j up x z) (hc : Rank.Projection.Clean P)
    (hx : x ∈ P) (hz : z ∈ P) (hi : i ≤ a) (hab : a ≤ b) (hj : b ≤ j) :
    Aside P a b up x z :=
  ⟨h.within hc hx hz hi (hab.trans hj),h.within hc hx hz (hi.trans hab) hj⟩

theorem flip_iff (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hy : y ∈ P) (hab : a ≤ b) :
    x ≠ y ∧ a ≤ tick P x y ∧ tick P x y < b ↔
      (position P a up x < position P a up y ∧ position P b up y < position P b up x) ∨
      (position P a up y < position P a up x ∧ position P b up x < position P b up y) := by
  have h₀ : x ≠ y ∧ a ≤ tick P x y ∧ tick P x y < b ↔
      (place P a x < place P a y ∧ place P b y < place P b x) ∨
      (place P a y < place P a x ∧ place P b x < place P b y) := by
    rw [←SpanCount.meets_iff hc hx hy hab,←SpanCount.meets_iff hc hy hx hab]
    constructor
    · rintro ⟨hne,h⟩
      rcases lt_or_gt_of_ne (hc.re_ne hx hy hne) with hl|hl
      · exact Or.inl ⟨hl,h⟩
      exact Or.inr ⟨hl,by rw [tick_symm];exact h⟩
    rintro (h|h)
    · exact SpanCount.link h
    exact (SpanCount.link h).symm
  cases up
  · simpa only [position,Bool.false_eq_true,ite_false,neg_lt_neg_iff,or_comm] using h₀
  exact h₀

theorem Aside.avoids (h : Aside P a b up x z) (hc : Rank.Projection.Clean P)
    (hx : x ∈ P) (hz : z ∈ P) (ha : a ≤ tick P x z) (hb : tick P x z < b) : False := by
  rcases (flip_iff (up:=up) hc hx hz (ha.trans hb.le)).mp ⟨h.ne,ha,hb⟩ with hh|hh
  · exact h.2.not_gt hh.2
  exact h.1.not_gt hh.1

theorem retain_order (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hz : z ∈ P)
    (hi : i ≤ t) (hj : t ≤ j) (h : position P i up x ≤ position P i up z)
    (hn : ¬(i ≤ tick P x z ∧ tick P x z < j)) :
    position P t up x ≤ position P t up z := by
  by_contra! he
  have hne : x ≠ z := fun hh => he.ne (congrArg _ hh.symm)
  have ht := h.lt_of_ne fun he => hne (position_inj hc i up hx hz he)
  obtain ⟨_,h₁,h₂⟩ := (flip_iff (up:=up) hc hx hz hi).mpr (Or.inl ⟨ht,he⟩)
  exact hn ⟨h₁,h₂.trans_le hj⟩

/-- If y changes sides with both x and u, it changes sides with any intervening wire. -/
theorem trapped (hc : Rank.Projection.Clean P)
    (hx : x ∈ P) (hu : u ∈ P) (hz : z ∈ P) (hy : y ∈ P) (hab : a ≤ b)
    (ha : position P a up x < position P a up z)
    (ha' : position P a up z ≤ position P a up u)
    (hb : position P b up x < position P b up z)
    (hb' : position P b up z ≤ position P b up u)
    (hxy : x ≠ y ∧ a ≤ tick P x y ∧ tick P x y < b)
    (huy : u ≠ y ∧ a ≤ tick P u y ∧ tick P u y < b) :
    z ≠ y ∧ a ≤ tick P z y ∧ tick P z y < b := by
  apply (flip_iff (up:=up) hc hz hy hab).mpr
  rcases (flip_iff (up:=up) hc hx hy hab).mp hxy with h₁|h₁ <;>
    rcases (flip_iff (up:=up) hc hu hy hab).mp huy with h₂|h₂
  · exact Or.inl ⟨ha'.trans_lt h₂.1,h₁.2.trans hb⟩
  · exact False.elim ((hb.trans_le hb').not_gt (h₂.2.trans h₁.2))
  · exact False.elim ((ha.trans_le ha').not_gt (h₂.1.trans h₁.1))
  exact Or.inr ⟨h₁.1.trans ha,hb'.trans_lt h₂.2⟩

end Directions.BandGap.Lift.Shelves
