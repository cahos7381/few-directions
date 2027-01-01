/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDTables

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! Both finite combinatorial prices have exactly the same attainable
spectra on real and complex baselines when all template data are real. -/

open RealModel

namespace Reals

variable {d k : ℕ} {mark : Bool} {q : ℝ} {v : Fin d → ℝ}
  {A : Finset ℝ} {X : Finset ℂ}

def joint (A : Finset ℝ) (q : ℝ) (v : Fin d → ℝ) := Tables.joint A q (steps v)

def missed (A : Finset ℝ) (q : ℝ) (v : Fin d → ℝ) := Tables.missed A q (steps v)

theorem lift_costs (A : Finset ℝ) (q : ℝ) (v : Fin d → ℝ) :
    SharpD.joint (A.image Complex.ofReal) q (lift v)=joint A q v ∧
    (SharpD.missed (A.image Complex.ofReal) q (lift v)).card=(missed A q v).card := by
  have hu := Tables.transport (A:=A) (B:=steps v) Complex.ofReal_add
    (Complex.ofReal_mul q) Complex.ofReal_injective.injOn
  rw [steps_cast] at hu
  exact hu.2

theorem shadow_add (c : ℝ) (x y : ℂ) : shadow c (x+y)=shadow c x+shadow c y := by
  simp [shadow]
  ring

theorem shadow_mul (c q : ℝ) (x : ℂ) : shadow c ((q:ℂ)*x)=q*shadow c x := by
  simp [shadow]
  ring

theorem shadow_steps (c : ℝ) (v : Fin d → ℝ) :
    (SharpD.steps (lift v)).image (shadow c)=steps v := by
  rw [←steps_cast,image_image]
  exact (image_congr (g:=id) (fun x _ => by simp [shadow])).trans image_id

theorem project_all (hX : Fibres.eligible mark k X) (q : ℝ) (v : Fin d → ℝ) :
    ∃ A : Finset ℝ, eligible mark k A ∧
      joint A q v=SharpD.joint X q (lift v) ∧
      (missed A q v).card=(SharpD.missed X q (lift v)).card ∧
      Cartesian.excess A (template q v)=excess X (SharpD.template q (lift v)) := by
  let T := SharpD.template q (lift v)
  have hT : RealTemplate T := by
    unfold T
    rw [←template_cast]
    exact real_lift _
  have hr : ∀ p∈scene X T, p.2.im=0 := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨a,_,rfl⟩ := mem_image.mp hp
      rfl
    exact (hT p hp).2
  obtain ⟨c,hi,_,_,hd⟩ := generic_scene _ hr
    (Tables.sites X (q:ℂ) (SharpD.steps (lift v)))
  have hu := Tables.transport (shadow_add c) (shadow_mul c q) hi
  rw [shadow_steps] at hu
  refine ⟨X.image (shadow c),⟨hu.1.trans hX.1,fun h => ?_⟩,hu.2.1,hu.2.2,?_⟩
  · exact ⟨mem_image.mpr ⟨_,(hX.2 h).1,by simp [shadow]⟩,
      mem_image.mpr ⟨_,(hX.2 h).2,by simp [shadow]⟩⟩
  rw [scene_map hT] at hd
  rw [Cartesian.excess_eq,template_cast,excess,excess,
    card_image_of_injective _ Complex.ofReal_injective,hu.1,hd]

theorem project_costs (hX : Fibres.eligible mark k X) (q : ℝ) (v : Fin d → ℝ) :
    ∃ A : Finset ℝ, eligible mark k A ∧
      joint A q v=SharpD.joint X q (lift v) ∧
      (missed A q v).card=(SharpD.missed X q (lift v)).card := by
  obtain ⟨A,ha,hj,hm,_⟩ := project_all hX q v
  exact ⟨A,ha,hj,hm⟩

def prices (f : Finset ℝ → ℕ) (k : ℕ) (mark : Bool) :=
  {n | ∃ A, eligible mark k A ∧ f A=n}

def minimum (f : Finset ℝ → ℕ) (k : ℕ) (mark : Bool) :=
  sInf (prices f k mark)

theorem joint_prices (q : ℝ) (v : Fin d → ℝ) (k : ℕ) (mark : Bool) :
    prices (fun A => joint A q v) k mark =
      SharpD.prices (fun X => SharpD.joint X q (lift v)) k mark := by
  ext n
  constructor
  · rintro ⟨A,ha,rfl⟩
    exact ⟨_,lift_eligible ha,(lift_costs A q v).1⟩
  rintro ⟨X,hX,rfl⟩
  obtain ⟨A,ha,h,_⟩ := project_costs hX q v
  exact ⟨A,ha,h⟩

theorem escape_prices (q : ℝ) (v : Fin d → ℝ) (k : ℕ) (mark : Bool) :
    prices (fun A => (missed A q v).card) k mark =
      SharpD.prices (fun X => (SharpD.missed X q (lift v)).card) k mark := by
  ext n
  constructor
  · rintro ⟨A,ha,rfl⟩
    exact ⟨_,lift_eligible ha,(lift_costs A q v).2⟩
  rintro ⟨X,hX,rfl⟩
  obtain ⟨A,ha,_,h⟩ := project_costs hX q v
  exact ⟨A,ha,h⟩

end Reals

end Directions.Critical.ComplexGap.SharpD
