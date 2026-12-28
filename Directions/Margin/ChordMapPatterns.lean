module

public import Directions.Margin.ChordMapQuartic
public import Directions.JamisonSharpRigidity

/-!
# The three Euclidean alternatives and their separation by circle intersections
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

def OnRound (P : Finset ℂ) : Prop :=
  ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ ∀ z ∈ P, ‖z-c‖ = r

def WithCentre (P : Finset ℂ) : Prop :=
  ∃ c ∈ P, ∃ r : ℝ, 0 < r ∧ ∀ z ∈ P, z ≠ c → ‖z-c‖ = r

def ThinCircles (P : Finset ℂ) : Prop :=
  ∀ c : ℂ, ∀ r : ℝ, (P.filter fun x => ‖x-c‖ = r).card ≤ 5

def Alternatives (P : Finset ℂ) (m k : ℕ) : Prop :=
  (OnRound P ∧ (lengths P).card = m/2) ∨
  (WithCentre P ∧ (lengths P).card = m/2+1) ∨
  (ThinCircles P ∧ BoundedPairs P k ∧ P.card * (P.card-1) ≤ k * (lengths P).card)

theorem thin_map (hF : ¬round F) (hu : ∀ x ∈ P, x ≠ 0 → ‖x‖ = 1) :
    ThinCircles (P.image F) := by
  intro c r
  rw [filter_image]
  refine card_image_le.trans ?_
  let T := P.filter fun x => ‖F x - c‖ = r
  have hq : (T.erase 0).card ≤ 4 := circle_four (F:=F) (v:=c) (r:=r) hF
    (fun x hx => hu x (mem_filter.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1)
    (fun _ hx => (mem_filter.mp (mem_erase.mp hx).2).2)
  exact (card_le_card (insert_erase_subset 0 T)).trans
    ((card_insert_le ..).trans (Nat.add_le_add_right hq 1))

theorem thin_excludes (hn : 7 ≤ P.card) (ht : ThinCircles P) :
    ¬ OnRound P ∧ ¬ WithCentre P := by
  constructor
  · rintro ⟨c,r,_,h⟩
    have hs : P ⊆ P.filter (fun x => ‖x-c‖ = r) :=
      fun x hx => mem_filter.mpr ⟨hx,h x hx⟩
    have := (card_le_card hs).trans (ht c r)
    omega
  rintro ⟨c,hc,r,_,h⟩
  have hs : P.erase c ⊆ P.filter (fun x => ‖x-c‖ = r) := by
    intro x hx
    obtain ⟨hx',hx⟩ := mem_erase.mp hx
    exact mem_filter.mpr ⟨hx,h x hx hx'⟩
  have := (card_le_card hs).trans (ht c r)
  have := card_erase_add_one hc
  omega

theorem circle_map (hr : round F) (hu : ∀ x ∈ P, ‖x‖ = 1) : OnRound (P.image F) := by
  obtain ⟨r,hp,he⟩ := round_scale hr
  refine ⟨F 0,r,hp,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  rw [he,sub_zero,hu x hx,mul_one]

theorem centre_map (hr : round F) (h₀ : 0 ∈ P) (hu : ∀ x ∈ P, x ≠ 0 → ‖x‖ = 1) :
    WithCentre (P.image F) := by
  obtain ⟨r,hp,he⟩ := round_scale hr
  refine ⟨F 0,mem_image_of_mem F h₀,r,hp,?_⟩
  intro z hz hne
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  rw [he,sub_zero,hu x hx (fun h => hne (congrArg F h)),mul_one]

end Chord

end Directions
