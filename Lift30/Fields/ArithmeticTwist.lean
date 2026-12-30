/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticArc

/-!
# A phase-separating lift of short circular coordinates
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace Compression

open Real (pi)
variable {ψ : ℂ → ℝ}

def slopes (P : Finset ℂ) (ψ : ℂ → ℝ) :=
  P.image ψ+P.image ψ-(P.image ψ+P.image ψ)

def targets (P : Finset ℂ) (ψ : ℂ → ℝ) :=
  insert 0 (P.image ψ ∪ slopes P ψ ∪
    (((P.image ψ ×ˢ slopes P ψ) ×ˢ range ((codes P).card+3)).image
        (fun r => r.1.1 + r.2*r.1.2)))

def twist (ψ : ℂ → ℝ) (f : ℝ → ℂ) (x : ℂ) := x*f (ψ x)
def lifted (P : Finset ℂ) (ψ : ℂ → ℝ) (f : ℝ → ℂ) := P.image (twist ψ f)

structure Twisting (P : Finset ℂ) (ψ : ℂ → ℝ) (j : ℕ) (f : ℝ → ℂ) : Prop
    extends Short P ψ j where
  char : AddChar (targets P ψ) f

theorem slope_mem (hd : δ∈slopes P ψ) : δ∈targets P ψ :=
  mem_insert_of_mem (mem_union_left _ (mem_union_right _ hd))

theorem target_mem (hx : x∈P) : ψ x∈targets P ψ :=
  mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hx)))

theorem progression_mem (hx : x∈P) (hd : δ∈slopes P ψ) (hi : i≤(codes P).card+2) :
    ψ x+i*δ∈targets P ψ :=
  mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨((ψ x,δ),i),mem_product.mpr
    ⟨mem_product.mpr ⟨mem_image_of_mem _ hx,hd⟩,mem_range.mpr (by omega)⟩,rfl⟩))

namespace Twisting
variable (o : Twisting P ψ j f)
include o

theorem tw_unit (hx : x∈P) : ‖twist ψ f x‖=1 := by
  rw [twist,norm_mul,o.unit _ hx,o.char.unit,one_mul]

theorem all_unit : UnitSet (lifted P ψ f) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact o.tw_unit hy

theorem phase (hx : x∈P) : φ (twist ψ f x)=φ x+φ (f (ψ x)) :=
  phase_mul (o.unit _ hx) (o.char.unit _)

theorem collapse (hx : x∈P) (hy : y∈P) (he : φ (twist ψ f x)=φ (twist ψ f y)) :
    ψ x=ψ y := by
  rw [o.phase hx,o.phase hy,o.pure _ hx _ hy] at he
  exact o.char.sep _ (target_mem hx) _ (target_mem hy) (add_left_cancel he)

theorem many : 2≤Corona.classes (lifted P ψ f) := by
  obtain ⟨x,hx,y,hy,he⟩ := o.spread
  exact one_lt_card.mpr ⟨_,mem_image_of_mem _ (mem_image_of_mem _ hx),
    _,mem_image_of_mem _ (mem_image_of_mem _ hy),fun e => he (o.collapse hx hy e)⟩

theorem injective : Set.InjOn (twist ψ f) (P:Set ℂ) := by
  intro x hx y hy e
  have he := o.collapse hx hy (congrArg φ e)
  rw [twist,twist,he] at e
  exact mul_right_cancel₀ (unit_ne (o.char.unit _)) e

theorem size : (lifted P ψ f).card=P.card := card_image_of_injOn o.injective

theorem anti (ha : AntipodeFree P) : AntipodeFree (lifted P ψ f) := by
  intro v hv hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨y,hy,e⟩ := mem_image.mp hn
  have he := o.collapse hy hx ((congrArg φ e).trans (phase_neg (o.tw_unit hx)))
  rw [twist,twist,he,←neg_mul] at e
  exact ha _ hx (mul_right_cancel₀ (unit_ne (o.char.unit _)) e ▸ hy)

theorem powers_eq (hh : 0<h) (hx : x∈P) (hy : y∈P)
    (he : twist ψ f x^h=twist ψ f y^h) : x^h=y^h := by
  have e := o.collapse hx hy ((phase_eq (o.tw_unit hx) (o.tw_unit hy)).mpr ⟨h,hh,he⟩)
  rw [twist,twist,e,mul_pow,mul_pow] at he
  exact mul_right_cancel₀ (pow_ne_zero _ (unit_ne (o.char.unit _))) he

end Twisting

end Compression

end Directions.BandGap.Lift.Drop.Gram.Window
