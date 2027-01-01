/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Growth.CGShapePhase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Finite phase orbits and the number of reciprocal letters. -/

namespace ComplexGap

namespace Shape

open Wulff
open scoped Topology

open scoped Pointwise
open Algebraic

variable {D f m n : ℕ} {q : Fin D → ℂˣ} {L : Finset ℂ}

theorem representatives (hf : 0<f) (hL : ∀ x∈L,x≠0) :
    ∃ R : Finset ℂ, R⊆L ∧ L⊆phases f*R ∧ (phases f*R).card=f*R.card := by
  let I := L.image (·^f)
  have he : ∀ x∈I,∃ y∈L,y^f=x := fun _ h => mem_image.mp h
  choose! r hr hr' using he
  let R := I.image r
  have hs : R⊆L := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact hr a ha
  refine ⟨R,hs,?_,?_⟩
  · intro x hx
    have h : x^f∈I := mem_image_of_mem _ hx
    have hn := hL _ (hr _ h)
    refine Finset.mem_mul.mpr ⟨x/r (x^f),?_,_,mem_image_of_mem r h,div_mul_cancel₀ _ hn⟩
    rw [phase_iff hf,div_pow,hr' _ h,div_self (pow_ne_zero _ (hL _ hx))]
  nth_rw 2 [←phase_card hf]
  apply card_mul_iff.mpr
  rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨x',y'⟩ ⟨hx',hy'⟩ h
  change x*y=x'*y' at h
  have hh := congrArg (·^f) h
  simp only [mul_pow,(phase_iff hf).mp hx,(phase_iff hf).mp hx',one_mul] at hh
  have eq : y=y' := by
    change y∈I.image r at hy
    change y'∈I.image r at hy'
    obtain ⟨a,ha,he⟩ := mem_image.mp hy
    obtain ⟨b,hb,he'⟩ := mem_image.mp hy'
    rw [←he,←he',hr' _ ha,hr' _ hb] at hh
    rw [←he,←he',hh]
  subst y'
  exact Prod.ext (mul_right_cancel₀ (hL y (hs hy)) h) rfl

theorem rep_bound {R : Finset ℂ} {x : ℂ}
    (hx : x≠0) (hp : ∀ z∈phases f,x*z∈levels q m)
    (hr : R⊆levels q n) (hc : (phases f*R).card=f*R.card) :
    f*R.card≤(levels q (n+m)).card := by
  have h : (phases f*R).image (x*·) ⊆ levels q (n+m) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨w,hw,t,ht,rfl⟩ := Finset.mem_mul.mp hz
    rw [←mul_assoc,add_comm n]
    exact multiply (hp w hw) (hr ht)
  rw [←hc,←card_image_of_injective _ (mul_right_injective₀ hx)]
  exact card_le_card h

def phase_letters (P R : Finset ℂ) := (P ×ˢ R).image fun z => z.1/z.2

theorem phase_cover (hf : 0<f) {x : ℂ} (hx : x≠0)
    (hp : ∀ z∈phases f,x*z∈levels q m) :
    Nonempty (Cover q (f.totient/f)) := by
  obtain ⟨P,hP,c,hc,hW⟩ := phase_words hf
  refine ⟨⟨by positivity,m,c,hc,?_⟩⟩
  intro n
  obtain ⟨R,hr,hs,hu⟩ := representatives hf (L:=levels q n) (fun _ h => nonzero h)
  refine ⟨phase_letters P R,?_,?_⟩
  · have hk := rep_bound hx hp hr hu
    have h : (phase_letters P R).card≤f.totient*R.card :=
      card_image_le.trans (by rw [card_product];exact Nat.mul_le_mul_right _ hP)
    apply (Nat.cast_le.mpr h).trans
    rw [Nat.cast_mul,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc,mul_comm _ (f:ℝ)]
    exact mul_le_mul_of_nonneg_left (by unfold size;exact_mod_cast hk) (by positivity)
  intro t ht
  obtain ⟨w,hw,y,hy,rfl⟩ := Finset.mem_mul.mp (hs ht)
  have hu := hW _ (div_phase hf (one_phase hf) hw)
  rw [show 1/(w*y)=(1/y)*(1/w) by simp [mul_comm]]
  simpa only [mul_one] using subst_words (a:=1/y) (E:=phase_letters P R) (c:=1) hu (by
    intro z hz
    exact Word.atom (mem_image.mpr ⟨(z,y),mem_product.mpr ⟨hz,hy⟩,by simp [div_eq_mul_inv,mul_comm]⟩))

end Shape

end ComplexGap

end Directions.Critical
