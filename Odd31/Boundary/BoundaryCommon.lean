/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundaryAmplify
public import Odd31.Boundary.BoundaryCover

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! When all affine images fit in a single small set, each quotient
costs just one error, and a three-term product gives a translation. -/

variable {A D : Finset ℝ} {S : Finset ℂ} {x y : ℂ} {r : ℕ}

def act (z : ℂ) (u : ℝ) := z.re*u+z.im

def ratio (z w : ℂ) (u : ℝ) := (act w u-z.im)/z.re

def Cover (A : Finset ℝ) (S : Finset ℂ) (D : Finset ℝ) : Prop :=
  ∀ z∈S, A.image (act z) ⊆ D

theorem act_inj (h : x.re≠0) : Function.Injective (act x) :=
  fun _ _ he => mul_left_cancel₀ h (add_right_cancel he)

theorem ratio_near (hc : Cover A S D) (hd : D.card ≤ A.card+r)
    (hn : ∀ z∈S,z.re≠0) (hx : x∈S) (hy : y∈S) : Near A r (ratio x y) := by
  have h₁ := hn x hx
  have hi := act_inj h₁
  have he (u : ℝ) : act x (ratio x y u) = act y u := by
    change x.re*((act y u-x.im)/x.re) + x.im = _
    rw [mul_div_cancel₀ _ h₁,sub_add_cancel]
  refine ⟨fun u v h => act_inj (hn _ hy) ((he u).symm.trans ((congrArg _ h).trans (he v))),?_⟩
  have hs : (A.image (ratio x y) \ A).image (act x) ⊆ D \ A.image (act x) := by
    intro u hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    obtain ⟨hw,hz⟩ := mem_sdiff.mp hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    refine mem_sdiff.mpr ⟨hc y hy (mem_image.mpr ⟨_,hv,(he _).symm⟩),?_⟩
    intro hh
    obtain ⟨a,ha,ha'⟩ := mem_image.mp hh
    exact hz (hi ha' ▸ ha)
  have hm := card_le_card hs
  rw [card_image_of_injective _ hi,card_sdiff_of_subset (hc x hx),
    card_image_of_injective _ hi] at hm
  omega

theorem triple_seed (hc : Cover A S D) (hd : D.card ≤ A.card+r)
    (hn : ∀ z∈S,z.re≠0) (hnc : ¬Collinear ℝ (S : Set ℂ)) :
    ∃ B : Finset ℝ, Moves A (3*r) B ∧ S.card ≤ 3*(B.card-1) := by
  obtain ⟨u,hu,v,hv,_,hp⟩ := large_image hnc
  have hu' := hn _ hu
  have hv' := hn _ hv
  let f (z : ℂ) := det (z-u) (u-v)/(u.re*v.re)
  refine ⟨S.image f,?_,hp f ?_⟩
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    have hz' := hn _ hz
    have he : (fun w => w+f z) = ratio u z ∘ ratio v u ∘ ratio z v := by
      funext w
      simp only [ratio,act,Function.comp_apply,f,det,Complex.sub_re,Complex.sub_im]
      field_simp
      ring
    rw [he,show 3*r=r+(r+r) by omega]
    exact (ratio_near hc hd hn hu hz).comp
      ((ratio_near hc hd hn hv hu).comp (ratio_near hc hd hn hz hv))
  intro x _ y _ he
  have hu' : det (x-u) (u-v) = det (y-u) (u-v) :=
    (div_left_inj₀ (mul_ne_zero hu' hv')).mp he
  rw [det_sub_left,det_sub_left] at hu'
  rw [det_sub_left]
  linarith

theorem scales (hc : Cover A S D) (hd : D.card ≤ A.card+r)
    (h₀ : 1∈S) (hn : ∀ z∈S,z.re≠0)
    (hs : ∃ z∈S, z.re≠1 ∧ z.re≠-1) :
    ∃ q : ℝ, 1<q ∧ Words.Conjugates A r q := by
  obtain ⟨z,hz,h₁,h₂⟩ := hs
  have he : ratio 1 z = act z := by funext w; simp [ratio]
  have hh := ratio_near hc hd hn h₀ hz
  rw [he] at hh
  exact Words.large_scale (hn _ hz) h₁ h₂ hh

end Boundary

end Directions.Critical
