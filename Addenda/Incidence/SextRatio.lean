module

public import Addenda.Incidence.SextEight

/-!
# Recovering the free parameter up to a finite ambiguity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sext

open scoped Classical
variable {P Q : Finset ℂ} {x y z : ℂ} {t : ℝ}

def readings (P : Finset ℂ) : Finset ℝ :=
  ((P ×ˢ P) ×ˢ (P ×ˢ P)).image fun q => ((q.1.1-q.1.2)/(q.2.1-q.2.2)).re

theorem parameter (h : affineClass (family t) = affineClass P) : t∈readings P := by
  obtain ⟨F,rfl⟩ := affineClass_eq_iff.mp h
  let u : ℂ := ⟨1,1⟩
  let v : ℂ := ⟨-1,1⟩
  have hn : u≠v := by norm_num [u,v,Complex.ext_iff]
  have ht : (t:ℂ)-(-(t:ℂ))=t • (u-v) := by
    apply Complex.ext <;> simp [u,v]
    ring
  refine mem_image.mpr ⟨((F t,F (-(t:ℂ))),F u,F v),?_,?_⟩
  · simp only [mem_product]
    exact ⟨⟨mem_image_of_mem _ (by simp [family]),mem_image_of_mem _ (by simp [family])⟩,
      mem_image_of_mem _ (by simp [family,sq,u]),mem_image_of_mem _ (by simp [family,sq,v])⟩
  change ((F (t:ℂ)-F (-(t:ℂ)))/(F u-F v)).re=t
  rw [affine_sub,ht,map_smul,←affine_sub,real_smul,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr (F.injective.ne hn)),ofReal_re]

theorem classes :
    {C : Set (Finset ℂ) | ∃ P : Finset ℂ, P.card=6 ∧ General P ∧
      (lines P).card=8 ∧ affineClass P=C}.Infinite := by
  let f (t : ℝ) := affineClass (family t)
  intro h
  have hm : (f '' Set.Ioo (0:ℝ) 1).Finite := by
    apply h.subset
    rintro _ ⟨t,⟨ht,hu⟩,rfl⟩
    exact ⟨_,six ht,general ht hu,eight ht hu,rfl⟩
  apply Set.Ioo_infinite (zero_lt_one : (0:ℝ)<1)
  apply Set.Finite.of_finite_fibers f hm
  rintro _ ⟨t,_,rfl⟩
  exact (readings (family t)).finite_toSet.subset fun _ hs => parameter hs.2

end Sext

end Directions
