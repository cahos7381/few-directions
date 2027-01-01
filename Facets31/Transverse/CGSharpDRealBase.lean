/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDLimit
public import Facets31.Real.CGRealEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! Transport of the scalar field of a real template, and of its
Cartesian coordinates, through the embedding into ℂ. -/

open IntermediateField RealModel

namespace Reals

variable {d : ℕ} {q : ℝ} {v : Fin d → ℝ}

def incl : ℝ →ₐ[ℚ] ℂ :=
  { Complex.ofRealHom with
    commutes' := by intro a;simp }

def lift (v : Fin d → ℝ) (i : Fin d) : ℂ := v i

theorem real_coeff (q : ℝ) (z : ℚ⟮(q:ℂ)⟯) :
    ∃ r : ℚ⟮q⟯, ((r:ℝ):ℂ)=(z:ℂ) := by
  have h : ℚ⟮(q:ℂ)⟯ ≤ IntermediateField.map incl ℚ⟮q⟯ :=
    adjoin_simple_le_iff.mpr ((mem_map _).mpr ⟨q,mem_adjoin_simple_self ..,rfl⟩)
  obtain ⟨x,hx,he⟩ := (mem_map _).mp (h z.property)
  exact ⟨⟨x,hx⟩,he⟩

theorem lift_independent (hv : LinearIndependent ℚ⟮q⟯ v) :
    LinearIndependent ℚ⟮(q:ℂ)⟯ (lift v) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  choose r hr using fun j => real_coeff q (a j)
  have he : ∑ j, r j • v j = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_zero]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) ha
    rw [IntermediateField.smul_def,smul_eq_mul,Complex.ofReal_mul,hr,
      IntermediateField.smul_def,smul_eq_mul]
    rfl
  apply Subtype.ext
  rw [←hr,(Fintype.linearIndependent_iff.mp hv) r he i]
  simp

def steps (v : Fin d → ℝ) : Finset ℝ := insert 0 (univ.image v)

def template (q : ℝ) (v : Fin d → ℝ) : Finset (ℝ × ℝ) :=
  insert (0,q⁻¹) ((steps v).image fun b => (-b,(1:ℝ)))

theorem steps_cast (v : Fin d → ℝ) :
    (steps v).image Complex.ofReal=SharpD.steps (lift v) := by
  simp [steps,SharpD.steps,image_image,Function.comp_def]
  rfl

theorem template_cast (q : ℝ) (v : Fin d → ℝ) :
    liftTemplate (template q v)=SharpD.template q (lift v) := by
  rw [liftTemplate,template,SharpD.template,←steps_cast,image_insert,image_image,image_image]
  simp [liftPoint,Function.comp_def,apex,row]

theorem template_card (hq : q≠1) (hv : LinearIndependent ℚ⟮q⟯ v) :
    (template q v).card=d+2 := by
  have hu := SharpD.template_card (by exact_mod_cast hq : (q:ℂ)≠1) (lift_independent hv)
  rwa [←template_cast,liftTemplate,card_image_of_injective _ liftPoint_injective] at hu

theorem least_eq (q : ℝ) (v : Fin d → ℝ) (k : ℕ) (mark : Bool) :
    Cartesian.leastExcess (template q v) k mark =
      Fibres.leastExcess (SharpD.template q (lift v)) k mark := by
  rw [Cartesian.least_eq,template_cast]

end Reals

end Directions.Critical.ComplexGap.SharpD
