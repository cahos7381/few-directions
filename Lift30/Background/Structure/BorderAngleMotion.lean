module

public import Lift30.Background.Results.JamisonBorderPath

/-!
# Transport of adjacent labels by the normalizing isometries
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


theorem spin_close (hu : UnitSet A) (hd : d≠0) (hf : A.image (multiplyBy d hd)=S)
    (hs : UnitSet S) (h : Near (products A) s t) :
    Near (products S) (d^2*s) (d^2*t) := by
  obtain ⟨hne,a,ha,he⟩ := h
  have hh := pow_ne_zero 2 hd
  refine ⟨fun e => hne (mul_left_cancel₀ hh e),a,ha,?_⟩
  intro z hz h₁ h₂
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := (mem_products hs).mp hz
  rw [←hf] at hx hy
  obtain ⟨x,hx0,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy0,rfl⟩ := mem_image.mp hy
  have hxy' : x≠y := fun e => hxy (by rw [e])
  rw [multiplyBy_apply,multiplyBy_apply,mul_mul_mul_comm,←sq] at h₁ h₂ ⊢
  have hv := he _ ((mem_products hu).mpr ⟨_,hx0,_,hy0,hxy',rfl⟩)
    (fun e => h₁ (by rw [e])) (fun e => h₂ (by rw [e]))
  rwa [height,height,mul_div_mul_left _ _ hh,mul_div_mul_left _ _ hh]

theorem reverse_height (hd : d≠0) :
    height (d*conj s) (d*conj t)= -height s t := by
  rw [height,height,mul_div_mul_left _ _ hd,←map_div₀,←map_neg,chart,chart,conj_re,conj_im,neg_div]

theorem flip_close (hu : UnitSet A) (hd : d≠0) (hf : A.image (Symmetry.reflection d)=S)
    (hs : UnitSet S) (h : Near (products A) s t) :
    Near (products S) (d^2*conj s) (d^2*conj t) := by
  obtain ⟨hne,a,ha,he⟩ := h
  have hh := pow_ne_zero 2 hd
  refine ⟨fun e => hne ((starRingEnd ℂ).injective (mul_left_cancel₀ hh e)),
    -a,neg_ne_zero.mpr ha,?_⟩
  intro z hz h₁ h₂
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := (mem_products hs).mp hz
  rw [←hf] at hx hy
  obtain ⟨x,hx0,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy0,rfl⟩ := mem_image.mp hy
  have hxy' : x≠y := fun e => hxy (by rw [e])
  rw [Symmetry.reflection_apply hd,Symmetry.reflection_apply hd,mul_mul_mul_comm,
    ←sq,←map_mul] at h₁ h₂ ⊢
  rw [reverse_height hh,reverse_height hh,neg_mul_neg,neg_mul_neg]
  exact he _ ((mem_products hu).mpr ⟨_,hx0,_,hy0,hxy',rfl⟩)
    (fun e => h₁ (by rw [e])) (fun e => h₂ (by rw [e]))

end Turn.Margin

end Directions
