module

public import Addenda.Limits.FreeReach

/-!
# A short relation is the only possible collision of formal labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Generic

open Atoms Frequency Tangencies
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}

def label (L : Mark → ℂ → ℤ) (i : Mark × ℂ) := L i.1 + face i.1.2 i.2

theorem collision (hh : 0 < h) (hy : Y ⊆ roots h) (Q : Dissociated Y m)
    (hu : u ≠ 0) (he : degree Y e = (Y.card:ℤ)-1) (hf : degree Y f = (Y.card:ℤ)-1)
    (h₁ : ∀ x ∈ Y, -7 ≤ e x ∧ e x ≤ 8) (h₂ : ∀ x ∈ Y, -7 ≤ f x ∧ f x ≤ 8)
    (ht : (u*dot Y id e)^conductor = (u*dot Y id f)^conductor) :
    ∀ x ∈ Y, e x = f x := by
  have hn := sound_id hh hy
  rw [mul_pow,mul_pow] at ht
  have hv := mul_left_cancel₀ (pow_ne_zero _ hu) ht
  have hp : (dot Y id (e-f))^conductor = 1 := by
    rw [dot_sub hn,div_pow,hv,div_self (pow_ne_zero _ (dot_ne hn f))]
  have hw : degree Y (e-f) = 0 := by
    simp only [degree,Pi.sub_apply,sum_sub_distrib] at he hf ⊢
    omega
  refine fun x hx => sub_eq_zero.mp (Q.free (e-f) ?_ hw hp x hx)
  intro y hy
  have := h₁ _ hy
  have := h₂ _ hy
  simp only [Pi.sub_apply]
  omega

theorem faithful (hh : 0 < h) (hy : Y ⊆ roots h) (Q : Dissociated Y m)
    (hu : u ≠ 0) (hl : ∀ i ∈ marks X, labels Y r u 7 i (L i)) :
    ∀ i ∈ marks X ×ˢ Y, ∀ j ∈ marks X ×ˢ Y,
      freq r (productOf Y) j ^ conductor = freq r (productOf Y) i ^ conductor →
      ∀ x ∈ Y, label L j x = label L i x := by
  have hm (i) (hi : i ∈ marks X ×ˢ Y) :
      degree Y (label L i) = (Y.card:ℤ)-1 ∧ (∀ x ∈ Y, -7 ≤ label L i x ∧ label L i x ≤ 8) ∧
      (u*dot Y id (label L i))^conductor = freq r (productOf Y) i ^ conductor := by
    obtain ⟨ha,hx⟩ := mem_product.mp hi
    obtain ⟨hd,he,hf⟩ := hl _ ha
    refine ⟨?_,?_,?_⟩
    · have hz := face_degree hx i.1.2
      simp only [degree,label,Pi.add_apply,sum_add_distrib] at hd hz ⊢
      omega
    · intro z hz
      have := he _ hz
      have := face_bound i.1.2 i.2 z
      simp only [label,Pi.add_apply]
      omega
    rw [label,dot_add (sound_id hh hy),factor_dot (x:=i.2) (sound_id hh hy i.2 hx) hx,
      ←mul_assoc,mul_pow,hf,←mul_pow]
    rfl
  intro i hi j hj ht
  obtain ⟨di,bi,pi⟩ := hm i hi
  obtain ⟨dj,bj,pj⟩ := hm j hj
  exact collision hh hy Q hu dj di bj bi (pj.trans (ht.trans pi.symm))

end Generic

end Trace

end Directions
