/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdPara
/-!
# Signed multiplicative transfer and exclusion of a hyperbolic centre
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


open Hyper

structure Hyperbolic (P : Finset ℂ) (α β : ℝ) (k : ℕ) (d₀ : Bool) : Prop where
  scale : α≠0
  step : β≠0
  free : β^2≠1
  length : 4≤k
  size : P.card=copies d₀ k
  mem : ∀ z, z∈P ↔ ∃ i<k, z=point α β i ∨ (d₀=true ∧ 0 < i ∧ z= -point α β i)

theorem hyp_point (ha : α≠0) (hb : β≠0) (i : ℕ) : Hyp (point α β i) :=
  mul_inv_cancel₀ (mul_ne_zero ha (pow_ne_zero i hb))

namespace MulChar
variable (o : MulChar (params P∪params P*params P) f) (hp : ∀ x∈P,Hyp x)
include o hp

theorem thin : Thin (picture P f) 2 := by
  refine ⟨picture_unit _ o.unit,by decide,by decide,by decide,?_⟩
  intro x hx y hy he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  rcases o.sep _ (mem_union_left _ (mem_image_of_mem _ ha))
      _ (mem_union_left _ (mem_image_of_mem _ hb))
      (hp _ ha).re_ne_zero (hp _ hb).re_ne_zero he with e|e
  · rw [e]
  rw [e,o.neg _ (hp _ hb).re_ne_zero,neg_sq]

theorem equal (hx : x∈P) (hy : y∈P) (he : f x.re=f y.re) : x=y :=
  (hp _ hx).eq (hp _ hy) (o.eq (mem_union_left _ (mem_image_of_mem _ hx))
    (mem_union_left _ (mem_image_of_mem _ hy))
    (hp _ hx).re_ne_zero (hp _ hy).re_ne_zero he)

theorem opposite (hx : x∈P) (hy : y∈P) (he : f x.re= -f y.re) : x= -y :=
  (hp _ hx).eq (hp _ hy).neg (o.opp (mem_union_left _ (mem_image_of_mem _ hx))
    (mem_union_left _ (mem_image_of_mem _ hy))
    (hp _ hx).re_ne_zero (hp _ hy).re_ne_zero he)

theorem size : (picture P f).card=P.card :=
  card_image_of_injOn fun _ hx _ hy => o.equal hp hx hy

theorem upper : products (picture P f) ⊆ (codes P).image (fun z => f (chart (-z))) :=
  transfer f _ o.unit fun x hx y hy hxy => by
    rw [(hp _ hx).slope (hp _ hy) hxy,o.mul _ _ (hp _ hx).re_ne_zero (hp _ hy).re_ne_zero]

theorem centre (hq : General Q) (hz : 0∈Q) (hs : P⊆Q) (hn : 25≤P.card) :
    2*P.card≤(codes Q).card := by
  have ha : AntipodeFree (picture P f) := by
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,he⟩ := mem_image.mp hy
    have he' := o.opposite hp hb ha he
    have h₀ : a≠0 := fun e => (hp _ ha).re_ne_zero (by rw [e];rfl)
    exact Filling.no_centre hq (hs ha) (he' ▸ hs hb) h₀ hz
  have ht := no_small_centre (o.thin hp) ha (by rwa [o.size hp])
  rw [o.size hp] at ht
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
  exact ht.trans ((card_le_card hm).trans card_image_le)

theorem relation (hx : x∈P) (hy : y∈P) (hz : z∈P) (hw : w∈P)
    (he : f x.re*f y.re=f z.re*f w.re) : x.re*y.re=z.re*w.re := by
  apply o.eq (mem_union_right _ (mul_mem_mul (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)))
    (mem_union_right _ (mul_mem_mul (mem_image_of_mem _ hz) (mem_image_of_mem _ hw)))
    (mul_ne_zero (hp _ hx).re_ne_zero (hp _ hy).re_ne_zero)
    (mul_ne_zero (hp _ hz).re_ne_zero (hp _ hw).re_ne_zero)
  rwa [o.mul _ _ (hp _ hx).re_ne_zero (hp _ hy).re_ne_zero,
    o.mul _ _ (hp _ hz).re_ne_zero (hp _ hw).re_ne_zero]

theorem separate (h : Spine (picture P f) a g k d₀)
    (hx : x∈P) (he : f x.re=a*g^0) (hf : f y.re=a*g^1) :
    (y.re/x.re)^2≠1 := by
  have hi : φ (f x.re)≠φ (f y.re) := by
    rw [he,hf,pow_zero,mul_one,pow_one,phase_mul h.anchor h.step]
    exact fun h' => (aperiodic_iff h.step).mp h.free (by linarith)
  intro ht
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (hp _ hx).re_ne_zero)] at ht
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with e|e
  · exact hi (by rw [e])
  exact hi (by rw [e,o.neg _ (hp _ hx).re_ne_zero,phase_neg (o.unit _)])

end MulChar

theorem hyper_centre (hq : General Q) (hz : 0∈Q) (hs : P⊆Q)
    (hp : ∀ x∈P,Hyp x) (hn : 25≤P.card) : 2*P.card≤(codes Q).card := by
  obtain ⟨_,o⟩ := mul_char (params P∪params P*params P)
  exact o.centre hp hq hz hs hn

end Directions.BandGap.Lift.Drop.Gram.Three
