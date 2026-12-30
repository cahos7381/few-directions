/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWindowPair

/-!
# A gap above twice the size for the hyperbola with a centre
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


open Hyper

theorem hyper_centre (hq : General Q) (hz : 0∈Q) (hs : P⊆Q)
    (hp : ∀ x∈P,Hyp x) : 5*P.card<2*(codes Q).card+20 := by
  obtain ⟨f,o⟩ := mul_char (params P∪params P*params P)
  have ha : AntipodeFree (picture P f) := by
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,he⟩ := mem_image.mp hy
    have he' := o.opposite hp hb ha he
    have h₀ : a≠0 := fun e => (hp _ ha).re_ne_zero (by rw [e];rfl)
    exact Filling.no_centre hq (hs ha) (he' ▸ hs hb) h₀ hz
  have ht := (thin_bound (o.thin hp)).centre (picture_unit P o.unit) ha
  rw [o.size hp,←halo_count (picture_unit P o.unit)] at ht
  have hm : halo (picture P f)⊆(codes Q).image (fun z => f (chart (-z))) := by
    refine union_subset ((o.upper hp).trans (image_mono _ (codes_mono hs))) ?_
    intro z hz'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have hv := hp _ hx
    have hx' : x≠0 := fun e => hv.re_ne_zero (by rw [e];rfl)
    have hh : chart (-code (x-0))= -(x.re*x.re) := by
      rw [sub_zero,chart_inverse_slope hv.im_ne_zero,div_eq_iff hv.im_ne_zero]
      unfold Hyp at hv
      linear_combination x.re*hv
    exact mem_image.mpr ⟨_,code_sub_mem (hs hx) hz hx',by
      rw [hh,o.neg _ (mul_ne_zero hv.re_ne_zero hv.re_ne_zero),
        o.mul _ _ hv.re_ne_zero hv.re_ne_zero,pow_two]⟩
  have hl := (card_le_card hm).trans card_image_le
  omega


end Directions.BandGap.Lift.Drop.Gram.Window
