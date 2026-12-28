module

public import Directions.Conic.GateChart

/-!
# Endpoint multiplicities are intrinsic to the normalized labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


def pairedAt (A : Finset ℂ) (s x : ℂ) : Prop := ∃ y∈A,x≠y ∧ x*y=s

def tally (A : Finset ℂ) (s : ℂ) := (A.filter (pairedAt A s)).card

theorem prod_unit (hu : UnitSet A) : UnitSet (products A) := by
  intro z hz
  obtain ⟨x,hx,y,hy,-,rfl⟩ := (mem_products hu).mp hz
  rw [norm_mul,hu _ hx,hu _ hy,one_mul]

theorem active_label (hP : Regular P) (hu : UnitSet (P.image F))
    (ha : At P i a) (hx : x∈P) :
    active P i x ↔ pairedAt (P.image F) (label F a) (F x) := by
  have h (y : ℂ) (hy : y∈P) (hne : x≠y) := product_label hP hx hy hne
    (hu _ (mem_image_of_mem _ hx)) (hu _ (mem_image_of_mem _ hy))
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨F y,mem_image_of_mem _ hy.snd,fun e => hy.ne (F.injective e),by
      rw [←h y hy.snd hy.ne,ha.eq hy]⟩
  rintro ⟨z,hz,hn,he⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  have hne : x≠y := fun e => hn (by rw [e])
  have hv := label_inj F (Units.ext ((h y hy hne).trans he))
  exact ⟨y,hx,hy,hne,by rw [tick,hv,(at_iff.mp ha).2]⟩

theorem tally_label (hP : Regular P) (hu : UnitSet (P.image F))
    (ha : At P i a) :
    tally (P.image F) (label F a)+(Wiring.holes P i).card=P.card := by
  have he : (P.image F).filter (pairedAt (P.image F) (label F a))=
      (P.filter (active P i)).image F := by
    ext y
    obtain ⟨x,rfl⟩ := F.surjective y
    simp only [mem_filter,mem_image,F.injective.eq_iff,exists_eq_right]
    exact and_congr_right (fun hx => (active_label hP hu ha hx).symm)
  rw [tally,he,card_image_of_injective _ F.injective,Wiring.holes,card_filter_add_card_filter_not]

end Turn.Shapes

end Directions
