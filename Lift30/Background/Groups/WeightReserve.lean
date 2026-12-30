module

public import Lift30.Background.Groups.WeightOutside

/-!
# Counting pairwise distinct charges to outside chords
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Energy Incidence
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q b' a' : G}

def choice (A : Finset G) (c x : G) :=
  if x*x∈restricted (single A c) then x else c/x

theorem choice_mem (hx : x∈endpoints A c) : choice A c x∈endpoints A c := by
  unfold choice
  split
  · exact hx
  exact reflect_mem hx

theorem Perfect.charge_mem (f : Perfect A k N) (hx : x∈endpoints A c) :
    choice A c x*choice A c x∈restricted (single A c) := by
  unfold choice
  split
  · assumption
  exact (f.alternative hx).resolve_left (by assumption)

theorem Small.charge_eq (f : Small A) (hx : x∈endpoints A c) (hy : y∈endpoints A c)
    (he : choice A c x*choice A c x=choice A c y*choice A c y) :
    y=x ∨ y=c/x := by
  have hh := f.same_square (choice_mem hx) (choice_mem hy) he
  unfold choice at hh
  split_ifs at hh
  · exact hh
  · rw [div_div_cancel] at hh
    exact hh.symm
  · rcases hh with hv|hv
    · exact .inr (by rw [←hv,div_div_cancel])
    exact .inl (by rw [←div_div_cancel c y,hv,div_div_cancel])
  rw [div_div_cancel] at hh
  rcases hh with hv|hv
  · exact .inl (by rw [←div_div_cancel c y,hv,div_div_cancel])
  exact .inr (by rw [←hv,div_div_cancel])

theorem Perfect.reserve (f : Perfect A k N) (c : G) :
    (endpoints A c).card≤2*(restricted (single A c)).card := by
  apply card_le_mul_card_image_of_maps_to (fun x hx => f.charge_mem hx)
  intro z _
  let W := (endpoints A c).filter fun x => choice A c x*choice A c x=z
  rcases W.eq_empty_or_nonempty with h|⟨x,hx⟩
  · change W.card≤2
    rw [h,card_empty]
    decide
  refine (card_le_card (t:={x,c/x}) ?_).trans card_le_two
  intro y hy
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  obtain ⟨hc,hd⟩ := mem_filter.mp hy
  rw [mem_insert,mem_singleton]
  exact f.small.charge_eq ha hc (hb.trans hd.symm)

theorem Perfect.outside (f : Perfect A k N) (h : 0<lost A) :
    lost A+1≤(A.card-(2*lost A+2+k)).choose 2 := by
  obtain ⟨c,⟨hc,he⟩,-⟩ := f.unique h
  have hh := f.reserve c
  have ht := loss_spec (single A c)
  have hw := single_card A c
  rw [paired_card] at hw
  obtain ⟨hx,hy⟩ := (f.center c (restricted_subset _ hc)).resolve_left he.ne'
  unfold excess at he hx
  rw [show A.card-(2*lost A+2+k)=(single A c).card by omega]
  omega

end Pressure

end Directions
