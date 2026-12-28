module

public import Directions.NearMinimum.CentralRowsCommon

/-!
# The set lost by one multiplicative shift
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

def lost (c : Chart X G) (b z : ℂ) :=
  X.filter (fun x => ¬∃ y ∈ X, c.point z*c.point x=c.point b*c.point y)

namespace Focus
variable (F₀ : Focus P X I T D Q)
include F₀

theorem loss (c : Chart X G) (b : ℂ) (hi : i ∈ contained I T X) :
    (lost c b (T i).a).card ≤ (missing P X I T c b).card+3 := by
  let A := lost c b (T i).a
  obtain ⟨hj,ht⟩ := mem_filter.mp hi
  have hx : (T i).a ∈ X := ht (by simp [Tri.pts])
  have h₁ : (A \ (T i).pts).card ≤ (missing P X I T c b).card := by
    apply card_le_card_of_injOn (ink (T i))
    · intro p hp
      obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
      obtain ⟨hp,hz⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨in_colors hi (F₀.sub hp) hp',?_⟩
      rintro ⟨y,hy,he⟩
      exact hz ⟨y,hy,(c.chord hx hp (Tri.outside hp').1).symm.trans he⟩
    intro p hp q hq he
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    obtain ⟨hq,hq'⟩ := mem_sdiff.mp hq
    exact rays_inj F₀.cfg.gen (F₀.cfg.proper i hj) (F₀.sub (mem_filter.mp hp).1)
      (F₀.sub (mem_filter.mp hq).1) hp' hq' ((ink_eq hp' hq').mpr he)
  have h₂ := card_sdiff_add_card_inter A (T i).pts
  have h₃ : (A ∩ (T i).pts).card ≤ 3 :=
    (card_le_card inter_subset_right).trans_eq (Tri.card (F₀.cfg.proper i hj))
  change A.card ≤ _
  omega

theorem visible (c : Chart X G) (b p : ℂ) (hp : p ∈ P) :
    ∃ J ⊆ contained I T X,
      (contained I T X).card ≤ J.card + (missing P X I T c b).card +
        (touching I T p).card ∧
      ∀ i ∈ J, p ∉ (T i).pts ∧ printed c b (ink (T i) p) := by
  let K := contained I T X \ touching I T p
  let J := K.filter (fun i => printed c b (ink (T i) p))
  have he (i) (hi : i ∈ K) : p ∉ (T i).pts := fun h =>
    (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hi).1).1,h⟩)
  have ht : K ⊆ contained I T X := sdiff_subset
  refine ⟨J,(filter_subset ..).trans ht,?_,fun i hi =>
    ⟨he i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩⟩
  have hs : (K \ J).card ≤ (missing P X I T c b).card := by
    apply card_le_card_of_injOn (fun i => ink (T i) p)
    · intro i hi
      obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
      exact mem_filter.mpr ⟨in_colors (ht hi) hp (he i hi),fun h => hj (mem_filter.mpr ⟨hi,h⟩)⟩
    intro i hi j hj hh
    have ha := (mem_sdiff.mp hi).1
    have hb := (mem_sdiff.mp hj).1
    exact F₀.cfg.fixed_observer (mem_filter.mp (ht ha)).1 (mem_filter.mp (ht hb)).1 hp
      (he i ha) (he j hb) hh
  have h₁ := card_sdiff_add_card_eq_card (show J ⊆ K from filter_subset ..)
  have h₂ := card_sdiff_add_card_inter (contained I T X) (touching I T p)
  have h₃ : (contained I T X ∩ touching I T p).card ≤ (touching I T p).card :=
    card_le_card inter_subset_right
  unfold K at h₁ hs
  omega

end Focus

end CompleteViews

end Directions
