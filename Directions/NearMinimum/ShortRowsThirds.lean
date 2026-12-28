module

public import Directions.NearMinimum.ShortRowsStencil

/-!
# Equilateral rows with three common forbidden products
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}

namespace Library
open RimRows ManyRim
variable {L₀ L₁ : Finset Tri} {h : ℕ}

theorem divides (hh : 0<h) (hn : 0<n) (hd : h ∣ n) :
    poly h ⊆ poly n := by
  intro x hx
  rw [mem_roots hn]
  obtain ⟨k,hk⟩ := hd
  rw [hk,pow_mul,(mem_roots hh).mp hx,one_pow]

theorem equilateral :
    ∃ u v, u ∈ poly 3 ∧ v ∈ poly 3 ∧ u≠1 ∧ v≠1 ∧ u≠v ∧ tile u v=poly 3 := by
  have ho := one_mem_roots (by decide : 0<3)
  have hc := card_erase_add_one ho
  rw [card_roots (by decide : 0<3)] at hc
  obtain ⟨u,hu,v,hv,he⟩ := one_lt_card.mp (show 1<((poly 3).erase 1).card by unfold poly;omega)
  obtain ⟨h₁,hu⟩ := mem_erase.mp hu
  obtain ⟨h₂,hv⟩ := mem_erase.mp hv
  refine ⟨u,v,hu,hv,h₁,h₂,he,eq_of_subset_of_card_le
    (insert_subset ho (insert_subset hu (singleton_subset_iff.mpr hv))) ?_⟩
  rw [card_roots (by decide : 0<3),tile]
  simp [h₁.symm,h₂.symm,he]

theorem excluded_thirds (he : tile u v=poly 3) (ha : x ∈ poly 6) :
    poly 3 ⊆ excluded x u v := by
  have h₁ : x^2 ∈ poly 3 := by
    rw [mem_roots (by decide : 0<3),←pow_mul]
    exact (mem_roots (by decide : 0<6)).mp ha
  have hp : 0<3 := by decide
  intro z hz
  refine mem_image.mpr ⟨(x^2)⁻¹*z,?_,mul_inv_cancel_left₀ (unit_ne (roots_unit hp h₁)) _⟩
  rw [he]
  exact mul_mem_roots hp (inv_mem_roots hp h₁) hz

theorem thirds (hh : 0<h) (hd : 3 ∣ h) (ha : A ⊆ poly h) (hs : A ⊆ poly 6) :
    ∃ u v, (∀ a ∈ A, (shapeRow u v a).Proper (poly h)) ∧
      (charted (poly h) (orbit u v A)).card+3≤h ∧
      ∀ a ∈ A, poly 3 ⊆ excluded a u v := by
  obtain ⟨u,v,hu,hv,h₁,h₂,he,ht⟩ := equilateral
  have h₀ : 0<3 := by decide
  have hsub := divides h₀ hh hd
  have hw (a) (hx : a ∈ A) := legal hh (hsub hu) (hsub hv) (ha hx) h₁ h₂ he
  have hq (a) (hx : a ∈ A) := excluded_thirds ht (hs hx)
  have hc := count hh hw (Subset.refl _) hsub hq
  rw [card_roots h₀] at hc
  exact ⟨u,v,hw,hc,hq⟩

end Library

end CompleteViews

end Directions
