module

public import Directions.Conic.JamisonBoundary

/-!
# First directions in any coordinate system without vertical pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid Phase
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}

theorem at_iff : At P i a ↔ a∈slopeSet P ∧ rank (slopeSet P) a=i := by
  constructor
  · rintro ⟨x,y,h,rfl⟩
    exact ⟨h.mem,h.at_tick⟩
  rintro ⟨ha,he⟩
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_codes.mp hz
  exact ⟨y,x,⟨hy,hx,hn.symm,he⟩,rfl⟩

theorem slope_count (hP : Regular P) : (slopeSet P).card=(lines P).card := by
  rw [card_lines,slopeSet]
  have hi (z : ℂ) (hz : z∈codes P) : wrap (chart z)=z := by
    obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_codes.mp hz
    exact hP.fan_edge (show Edge P (tick P y x) y x from ⟨hy,hx,hn.symm,rfl⟩)
  exact card_image_of_injOn (fun x hx y hy he => by rw [←hi _ hx,←hi _ hy,he])

theorem at_exists (hP : Regular P) (hi : i<(lines P).card) : ∃ a, At P i a := by
  let S := slopeSet P
  have he : S.image (rank S)=range S.card :=
    eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ hx => mem_range.mpr (rank_lt hx)))
      (by rw [card_image_of_injOn (rank_inj S),card_range])
  have hs : i∈S.image (rank S) := by rw [he,mem_range,slope_count hP];exact hi
  obtain ⟨a,ha,he⟩ := mem_image.mp hs
  exact ⟨a,at_iff.mpr ⟨ha,he⟩⟩

theorem first_rank (ha : At Q 0 a) (hs : slopeSet P⊆slopeSet Q) :
    rank (slopeSet P) a=0 := by
  have hh := card_le_card (filter_subset_filter (fun x => x<a) hs)
  exact Nat.eq_zero_of_le_zero (hh.trans_eq (at_iff.mp ha).2)

theorem second_rank (ha : At Q 0 a) (hb : At Q 1 b) (hs : slopeSet P⊆slopeSet Q)
    (h : a∈slopeSet P) : rank (slopeSet P) b=1 := by
  have hh := card_le_card (filter_subset_filter (fun x => x<b) hs)
  have hl := rank_strict h (ha.less hb (by decide))
  rw [first_rank ha hs] at hl
  exact le_antisymm (hh.trans_eq (at_iff.mp hb).2) hl

theorem from_slope (ha : a∈slopeSet P) :
    ∃ x∈P, ∃ y∈P, x≠y ∧ slope x y=a := by
  obtain ⟨x,y,hx,he⟩ := at_iff.mpr (show a∈slopeSet P ∧
    rank (slopeSet P) a=rank (slopeSet P) a from ⟨ha,rfl⟩)
  exact ⟨x,hx.fst,y,hx.snd,hx.ne,he⟩

theorem product_label (hP : Regular P) (hx : x∈P) (hy : y∈P) (hne : x≠y)
    (h₁ : ‖F x‖=1) (h₂ : ‖F y‖=1) :
    (label F (slope x y) : ℂ)=F x*F y := by
  have hu : Edge P (tick P x y) x y := ⟨hx,hy,hne,rfl⟩
  have ha : At P (tick P x y) (slope x y) := ⟨_,_,hu,rfl⟩
  rw [label_val,reflected hP ha hu h₁ h₂,neg_neg]

end Turn

end Directions
