module

public import Directions.NearMinimum.CentralRowsMixed

/-!
# Counting labels of rows not using the center
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Focus
variable (F₀ : Focus P X I T D Q)
include F₀

theorem few_shapes (c : Chart X G) (hj : J ⊆ contained I T X) (hn : 8 ≤ P.card) :
    (J.image fun i => c.shape (T i)).card ≤ 2*D := by
  let R := colors P I T
  let s := J.image fun i => c.shape (T i)
  let F (a : G × G) := (R.filter (fun w => c.reading w=a)).card
  have hb (a) (ha : a ∈ s) :
      base X (T (Classical.choose (mem_image.mp ha))) ⊆ R.filter (fun w => c.reading w=a) := by
    obtain ⟨hi,he⟩ := Classical.choose_spec (mem_image.mp ha)
    obtain ⟨hi,hs⟩ := mem_filter.mp (hj hi)
    intro w hw
    refine mem_filter.mpr ⟨F₀.base_sub hi hw,?_⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨hp,hm⟩ := mem_sdiff.mp hp
    exact (c.internal hs hp hm).trans he
  have hx := F₀.card
  have hl (a) (ha : a ∈ s) : P.card ≤ 2*F a := by
    have hu := F₀.base_size (hj (Classical.choose_spec (mem_image.mp ha)).1)
    have ht := card_le_card (hb a ha)
    unfold F
    omega
  have ht : s ⊆ R.image c.reading := by
    intro a ha
    have hp := hl a ha
    obtain ⟨w,hw⟩ := card_pos.mp (show 0<F a by omega)
    obtain ⟨hw,h⟩ := mem_filter.mp hw
    exact mem_image.mpr ⟨_,hw,h⟩
  have hu : ∑ a ∈ R.image c.reading, F a = R.card :=
    (card_eq_sum_card_fiberwise (fun _ h => mem_image_of_mem c.reading h)).symm
  apply Nat.le_of_mul_le_mul_right _ (show 0<P.card by omega)
  calc
    s.card*P.card = ∑ _ ∈ s, P.card := by simp
    _ ≤ ∑ a ∈ s, 2*F a := sum_le_sum hl
    _ = 2*∑ a ∈ s, F a := by rw [mul_sum]
    _ ≤ 2*∑ a ∈ R.image c.reading, F a :=
      Nat.mul_le_mul_left _ (sum_le_sum_of_subset ht)
    _ ≤ _ := by rw [hu,mul_assoc];exact Nat.mul_le_mul_left _ F₀.colors_le

theorem few_mixed (c : Chart X G) (hn : 8 ≤ P.card) (hj : J ⊆ contained I T X)
    (hi : i ∈ I) (hm : i ∉ contained I T X) :
    (base X (T i) ∩ colors P J T).card ≤ 4*D := by
  have hu : (base X (T i) ∩ colors P J T).card ≤ ((colors P J T).image c.reading).card :=
    card_le_card_of_injOn c.reading (fun _ hw => mem_image_of_mem _ (mem_inter.mp hw).2)
      ((F₀.variable_reading c hi hm).mono (by exact_mod_cast inter_subset_left))
  apply (hu.trans (card_le_card (F₀.read_pure c hj))).trans
  apply (card_union_le ..).trans
  rw [show (fun i => Chart.square (c.shape (T i))) =
    Chart.square ∘ (fun i => c.shape (T i)) from rfl,←image_image]
  have hs := F₀.few_shapes c hj hn
  have ht := (card_image_le (f:=Chart.square)).trans hs
  omega

end Focus

end CompleteViews

end Directions
