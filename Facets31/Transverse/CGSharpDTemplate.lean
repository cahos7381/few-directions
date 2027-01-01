/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDUpper

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! The normalized off-line template consists of a row at height one
and the point (0,1/q). We keep the directions internal to the
template explicitly, including their coincidences with transversals. -/

open IntermediateField

variable {d : ℕ} {q : ℂ} {v : Fin d → ℂ} {A : Finset ℂ}
  {z : Point}

def row (b : ℂ) : Point := (-b,1)

def template (q : ℂ) (v : Fin d → ℂ) : Finset Point :=
  insert (apex q) ((steps v).image row)

def extras (q : ℂ) (v : Fin d → ℂ) : Finset ℂ :=
  (steps v).image fun b => q*b/(q-1)

theorem template_mem : z∈template q v ↔ z=apex q ∨ ∃ b∈steps v,row b=z := by
  rw [template,mem_insert,mem_image]

theorem template_card (hq : q≠1) (hv : LinearIndependent ℚ⟮q⟯ v) :
    (template q v).card=d+2 := by
  have hn : 0∉univ.image v := by
    intro h
    obtain ⟨i,_,he⟩ := mem_image.mp h
    exact hv.ne_zero i he
  have he : apex q∉(steps v).image row := by
    intro h
    obtain ⟨b,_,hb⟩ := mem_image.mp h
    exact hq (inv_eq_one.mp (congrArg Prod.snd hb.symm))
  have hi : Function.Injective row := fun _ _ h => neg_injective (congrArg Prod.fst h)
  rw [template,card_insert_of_notMem he,card_image_of_injective _ hi,
    steps,card_insert_of_notMem hn,card_image_of_injective _ hv.injective,card_univ,
    Fintype.card_fin]

theorem template_nonzero (hq : q≠0) (hz : z∈template q v) : z.2≠0 := by
  rcases template_mem.mp hz with rfl|⟨b,_,rfl⟩
  · exact inv_ne_zero hq
  exact one_ne_zero

theorem template_active (hd : 1≤d) (hi : Infinite q) (hq : q≠0)
    (hv : LinearIndependent ℚ⟮q⟯ v) : Admissible (template q v) := by
  let i : Fin d := ⟨0,hd⟩
  have h₀ : row 0∈template q v := template_mem.mpr (Or.inr ⟨0,mem_insert_self ..,rfl⟩)
  have h₁ : row (v i)∈template q v :=
    template_mem.mpr (Or.inr ⟨_,mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)),rfl⟩)
  have ha : apex q∈template q v := mem_insert_self ..
  refine ⟨fun _ hz => template_nonzero hq hz,⟨_,h₀,_,ha,?_⟩,⟨_,h₀,_,h₁,_,ha,?_⟩⟩
  · simpa [apex,row] using hi
  simp [determinant,row,apex,hv.ne_zero i,sub_ne_zero.mpr (show q⁻¹≠1 from
    fun h => hi.ne_one (inv_eq_one.mp h))]

theorem slope_row (b x : ℂ) : ComplexGap.slope (row b) (x,0)=some (x+b) := by
  simp [ComplexGap.slope,row]

theorem slope_apex (hq : q≠0) (x : ℂ) :
    ComplexGap.slope (apex q) (x,0)=some (q*x) := by
  simp [ComplexGap.slope,apex,hq,mul_comm]

theorem slope_cross (hq : q≠0) (hn : q≠1) (b : ℂ) :
    ComplexGap.slope (row b) (apex q)=some (q*b/(q-1)) := by
  have h : 1≠q⁻¹ := fun he => hn (inv_eq_one.mp he.symm)
  simp only [ComplexGap.slope,row,apex,ite_eq_right h,zero_sub,neg_neg,Option.some.injEq]
  field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr hn]

end Directions.Critical.ComplexGap.SharpD
