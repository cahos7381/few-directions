module

public import Directions.Occupancy.Coordinates

/-!
# At most two supporting lines from an observer
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

/-- Both open half-planes bounded by the joining line contain a marked point. -/
def cuts (V : Finset ℂ) (x a : ℂ) : Prop :=
  (∃ b ∈ V, turn x a b < 0) ∧ ∃ c ∈ V, 0 < turn x a c

/-- Supporting rays from x, omitting the observer itself. -/
def supports (V : Finset ℂ) (x : ℂ) := V.filter fun a => x ≠ a ∧ ¬ cuts V x a

theorem mem_supports : a ∈ supports V x ↔ a ∈ V ∧ x ≠ a ∧ ¬ cuts V x a :=
  mem_filter

theorem reverse (x a b : ℂ) : turn x a b = -turn x b a := by
  simp only [turn,det]; ring

theorem signs (ha : a ∈ supports V x) (hb : b ∈ V) (hc : c ∈ V)
    (hn : turn x a c ≠ 0) (hl : 0 < turn x a b) : 0 < turn x a c :=
  lt_of_not_ge fun h => (mem_supports.mp ha).2.2
    ⟨⟨c,hc,lt_of_le_of_ne h hn⟩,b,hb,hl⟩

theorem no_three (hg : General P) (hs : V ⊆ P) (hx : x ∈ P)
    (ha : a ∈ supports V x) (hb : b ∈ supports V x) (hc : c ∈ supports V x)
    (hac : a ≠ c) (hbc : b ≠ c) (hp : 0 < turn x a b) : False := by
  obtain ⟨ha',hxa,-⟩ := mem_supports.mp ha
  obtain ⟨hb',hxb,hb''⟩ := mem_supports.mp hb
  obtain ⟨hc',hxc,-⟩ := mem_supports.mp hc
  have h₁ := signs ha hb' hc' (hg.turn_ne hx (hs ha') (hs hc') hxa hxc hac) hp
  have h₂ : turn x b c < 0 := by
    have h := hg.turn_ne hx (hs hb') (hs hc') hxb hxc hbc
    by_contra! hn
    exact hb'' ⟨⟨a,ha',by rw [reverse]; linarith⟩,c,hc',lt_of_le_of_ne hn h.symm⟩
  have h₃ := signs hc hb' ha' (hg.turn_ne hx (hs hc') (hs ha') hxc hxa hac.symm)
    (by rw [reverse]; linarith)
  rw [reverse] at h₁
  linarith

theorem supports_le (hg : General P) (hs : V ⊆ P) (hx : x ∈ P) :
    (supports V x).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp h
  obtain ⟨ha',hxa,-⟩ := mem_supports.mp ha
  obtain ⟨hb',hxb,-⟩ := mem_supports.mp hb
  rcases (hg.turn_ne hx (hs ha') (hs hb') hxa hxb hab).lt_or_gt with hn|hn
  · exact no_three hg hs hx hb ha hc hbc hac (by rw [reverse]; linarith)
  exact no_three hg hs hx ha hb hc hac hbc hn

end Occupancy
end Directions
