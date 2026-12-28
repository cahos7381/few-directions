module

public import Directions.Conic.GateOrder

/-!
# Every exposed pair can be realized by the first two slopes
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

namespace Cut
variable {d : ℝ} (o : Cut A s t w d a F)
include o

theorem initial : At (A.image F) 0 (scale s d a s) ∧ At (A.image F) 1 (scale s d a t) := by
  have h₁ := (o.forward o.fst).1
  have h₂ := (o.forward o.snd).1
  have h₃ := o.positive o.snd o.ne.symm
  have h₄ : scale s d a s=0 := by simp [scale]
  rw [h₄] at h₁
  rw [h₄,at_iff,at_iff]
  have he : (slopeSet (A.image F)).filter (·<0)=∅ := by
    apply eq_empty_of_forall_notMem
    intro b hb
    obtain ⟨h,h'⟩ := mem_filter.mp hb
    exact (o.slopes h).elim (fun e => h'.ne e) (fun hl => h'.not_ge (h₃.le.trans hl))
  have ht : (slopeSet (A.image F)).filter (·<scale s d a t)={0} := by
    ext b
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => (o.slopes h.1).resolve_right h.2.not_ge,by rintro rfl;exact ⟨h₁,h₃⟩⟩
  exact ⟨⟨h₁,by rw [Grid.rank,he,card_empty]⟩,⟨h₂,by rw [Grid.rank,ht,card_singleton]⟩⟩

theorem vacancies_eq : tally A s+tally A t+vacancies (A.image F) 0=2*A.card := by
  have hu : UnitSet ((A.image F).image F.symm) := by rw [image_affine_symm];exact o.unit
  have h₁ := tally_label o.reg hu o.initial.1
  have h₂ := tally_label o.reg hu o.initial.2
  rw [image_affine_symm,(o.forward o.fst).2,card_image_of_injective _ F.injective] at h₁
  rw [image_affine_symm,(o.forward o.snd).2,card_image_of_injective _ F.injective] at h₂
  rw [vacancies,zero_add]
  omega

end Cut

theorem Certificate.realize (h : Certificate A k) (hu : UnitSet A) :
    ∃ F : PlaneMap, Set.InjOn Complex.re ↑(A.image F) ∧ vacancies (A.image F) 0=k := by
  obtain ⟨s,hs,t,ht,hst,hf,he⟩ := h
  obtain ⟨w,d,a,F,o⟩ := cut_exists hu hs ht hst hf
  exact ⟨F,o.sep,by have := o.vacancies_eq;omega⟩

theorem attainable_iff (hu : UnitSet A) (hk : k<A.card) :
    Attained A k ↔ Certificate A k := by
  refine ⟨fun h => h.extract hu hk,fun h => ?_⟩
  obtain ⟨F,hs,hv⟩ := h.realize hu
  exact ⟨_,F.symm,0,image_affine_symm ..,hs,hv⟩

end Turn.Shapes

end Directions
