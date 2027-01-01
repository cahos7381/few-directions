/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelMass

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

variable {V : Type*} [DecidableEq V] {X : Type*}
variable {U W : Finset V} {D : V → Finset X} {F : V → X → Finset V}
variable {d : ℕ} {y c : ℝ}

def weight (D : V → Finset X) (F : V → X → Finset V) (S : Finset V) (n : V) : ℝ :=
  ((D n).filter fun x => F n x = S).card

theorem weight_translate {E : V → Finset X} {G : V → X → Finset V}
    {n n' : V} {f : X → X} (hf : Function.Injective f) (he : ∀ x∈D n,
      f x∈E n' ∧ F n x=G n' (f x)) (S : Finset V) :
    weight D F S n ≤ weight E G S n' := by
  apply Nat.cast_le.mpr
  rw [←card_image_of_injective _ hf]
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := he x hx
  exact mem_filter.mpr ⟨ha,hb.symm.trans h⟩

theorem weighted_sum (hf : ∀ n∈W, ∀ x∈D n, F n x ⊆ U)
    (a : V → Finset V → ℝ) :
    (∑ S∈U.powerset, ∑ n∈W, a n S * weight D F S n) =
      ∑ n∈W, ∑ x∈D n, a n (F n x) := by
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hm (x : X) (hx : x∈D n) : F n x ∈ U.powerset := mem_powerset.mpr (hf n hn x hx)
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to hm (fun x => a n (F n x)))
  refine sum_congr rfl fun S _ => ?_
  rw [weight,mul_comm,←nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun x hx => congrArg (a n) (mem_filter.mp hx).2.symm

theorem weighted_total (hf : ∀ n∈W, ∀ x∈D n, F n x ⊆ U) :
    (∑ S∈U.powerset, ∑ n∈W, weight D F S n) = ∑ n∈W, ((D n).card:ℝ) := by
  simpa using weighted_sum hf (fun _ _ => 1)


end Label

end ComplexGap

end Directions.Critical
