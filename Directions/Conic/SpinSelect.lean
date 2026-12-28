module

public import Directions.Conic.SpinCutCount

/-!
# Realizing every possible number of runs in a line of seats
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}
variable {R B : Finset ℕ} {b₀ a₀ : ℂ × ℂ} {H J : ℕ}
variable {σ : ℂ → ℕ}

def extra (l k : ℕ) := (range k).image fun j => l+1+2*j

theorem extra_card (l k : ℕ) : (extra l k).card=k := by
  rw [extra,card_image_of_injOn,card_range]
  intro i _ j _ he
  dsimp only at he
  omega

theorem extra_big (hi : i∈extra l k) : l < i := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  omega

theorem extra_apart (hi : i∈extra l k) : i+1∉extra l k := by
  intro hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,he⟩ := mem_image.mp hj
  omega

theorem ends_layout (hl : 0<l) (k : ℕ) :
    ends (range l ∪ extra l k)=insert (l-1) (extra l k) := by
  ext i
  rw [ends,mem_filter,mem_union,mem_union,mem_range,mem_range,mem_insert]
  constructor
  · rintro ⟨hi|hi,hn⟩
    · left
      have : ¬i+1<l := fun h => hn (.inl h)
      omega
    exact .inr hi
  rintro (rfl|hi)
  · have he : l-1+1∉extra l k := by intro h; have := extra_big h; omega
    exact ⟨.inl (by omega),not_or.mpr ⟨by omega,he⟩⟩
  have := extra_big hi
  exact ⟨.inr hi,not_or.mpr ⟨by omega,extra_apart hi⟩⟩

theorem layout (hk : k<n) (hh : n+k≤h) :
    ∃ R⊆range h, R.card=n ∧ (ends R).card=k+1 := by
  let l := n-k
  have hl : 0<l := by unfold l;omega
  have hd : Disjoint (range l) (extra l k) := by
    apply disjoint_left.mpr
    intro i hi he
    exact (extra_big he).not_gt (mem_range.mp hi)
  refine ⟨range l ∪ extra l k,union_subset (range_mono (by unfold l;omega)) ?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := mem_range.mp hj
    rw [mem_range]
    unfold l;omega
  · rw [card_union_of_disjoint hd,card_range,extra_card]
    unfold l;omega
  have hz : l-1∉extra l k := by intro hi;have := extra_big hi;omega
  rw [ends_layout hl,card_insert_of_notMem hz,extra_card]

end Turn

end Directions
