module

public import Lift30.Background.Structure.BorderFullEnds

/-!
# Affine invariance of the shorter gap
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
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


theorem rotate_step (hz : z≠0)
    (h : Symmetry.rotation z x*g^i=Symmetry.rotation z y) : x*g^i=y := by
  rw [Symmetry.rotation_apply hz,Symmetry.rotation_apply hz,mul_assoc] at h
  exact mul_left_cancel₀ hz h

theorem reflect_step (hg : ‖g‖=1) (hz : z≠0)
    (h : Symmetry.reflection z x*g^i=Symmetry.reflection z y) : y*g^i=x := by
  rw [Symmetry.reflection_apply hz,Symmetry.reflection_apply hz,mul_assoc] at h
  have he := mul_left_cancel₀ hz h
  apply (starRingEnd ℂ).injective
  rw [map_mul,←he,mul_assoc,unit_conj (by rw [norm_pow,hg,one_pow]),mul_one]

theorem Short.rigid (o : Short g p q r N) (o' : Short g p q k N)
    (he : (block g p q r).image F=block g p q k) :
    r=k ∧ (F=AffineEquiv.refl _ _ ∨ F=Symmetry.reflection (g^(p+q+r-1))) := by
  have hp := o.long
  have hq := o.short
  have hx := o.bounds
  have hy := o'.bounds
  have hc : 5≤(block g p q r).card := by rw [o.size];omega
  have h (x : ℂ) (hx : x∈block g p q r) : F x∈block g p q k :=
    he ▸ mem_image_of_mem F hx
  have hu (x : ℂ) (hx : x∈block g p q r) : ‖F x‖=1 := o'.unit _ (h x hx)
  have h₀ := fixed_centre F hc o.unit hu
  have hz : F 1≠0 := fun e => one_ne_zero (F.injective (e.trans h₀.symm))
  have hd := large_step o.prim le_rfl
  have hg := o.prim.norm'_eq_one o.positive.ne'
  have h₁ := h _ o.edges.1
  have h₂ := h _ o.edges.2
  rcases Symmetry.orthogonal F h₀ hc o.unit hu with hf|hf
  · have hf' : F 1=1 := by
      apply o'.left_unique h₁
      intro y hm i hi hl hh
      rw [←he] at hm
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hm
      rw [hf] at hh
      exact o.left_clear _ hx' i hi hl (rotate_step hz hh)
    have he' : F (g^(p+q+r-1))=g^(p+q+k-1) := by
      apply o'.right_unique h₂
      intro y hm i hi hl hh
      rw [←he] at hm
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hm
      rw [hf] at hh
      exact o.right_clear _ hx' i hi hl (rotate_step hz hh)
    rw [hf',Symmetry.rotation_one] at hf
    rw [hf,AffineEquiv.refl_apply] at he'
    have := hd.inj (unit_ne hg) (by omega) (by omega) he'
    exact ⟨by omega,.inl hf⟩
  have hf' : F 1=g^(p+q+k-1) := by
    apply o'.right_unique h₁
    intro y hm i hi hl hh
    rw [←he] at hm
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hm
    rw [hf] at hh
    exact o.left_clear _ hx' i hi hl (reflect_step hg hz hh)
  have he' : F (g^(p+q+r-1))=1 := by
    apply o'.left_unique h₂
    intro y hm i hi hl hh
    rw [←he] at hm
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hm
    rw [hf] at hh
    exact o.right_clear _ hx' i hi hl (reflect_step hg hz hh)
  rw [hf,Symmetry.reflection_apply hz,hf'] at he'
  have hc' : g^(p+q+k-1)=g^(p+q+r-1) := by
    have hw : ‖g^(p+q+r-1)‖=1 := by rw [norm_pow,hg,one_pow]
    exact mul_right_cancel₀ (unit_ne (by rw [norm_conj,hw] : ‖conj (g^(p+q+r-1))‖=1))
      (he'.trans (unit_conj hw).symm)
  have := hd.inj (unit_ne hg) (by omega) (by omega) hc'
  exact ⟨by omega,.inr (by rwa [hf',hc'] at hf)⟩

end Turn.Margin

end Directions
