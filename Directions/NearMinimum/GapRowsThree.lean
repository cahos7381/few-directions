module

public import Directions.NearMinimum.GapRowsExpand

/-!
# Three overlapping stencils from one polygon direction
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

open Board

theorem small_stencil (hn : 5≤n) (hk : 1≤k) (hl : k≤3) :
    ∃ (u v : ℂ) (A : Finset ℂ), A.card=ways n * (4-k) ∧
      (∀ a ∈ A, (shapeRow u v a).Proper (poly n)) ∧
      (charted (poly n) (orbit u v A)).card+k ≤ n := by
  have hp : 0<n := by omega
  have h₀ : 0<4 := by decide
  obtain ⟨z,hz,hz₄⟩ := exists_mem_notMem_of_card_lt_card
    (show (poly 4).card<(poly n).card by rw [card_roots h₀,card_roots hp];omega)
  let u := z^2
  let v := u^2
  have hu : u ∈ poly n := by rw [show u=z^2 from rfl,sq];exact mul_mem_roots hp hz hz
  have hv : v ∈ poly n := by rw [show v=u^2 from rfl,sq];exact mul_mem_roots hp hu hu
  have h₂ : v ≠ 1 := by
    rw [mem_roots h₀] at hz₄
    unfold v u
    rw [←pow_mul]
    exact hz₄
  have h₁ : u ≠ 1 := fun h => h₂ (by simp [v,h])
  have h₃ : u≠v := fun h => h₁ (mul_right_cancel₀ (unit_ne (roots_unit hp hu))
    (show u*u=1*u by rw [one_mul,←sq];exact h.symm))
  have ho := one_mem_roots hp
  have hb : ({1,z,u} : Finset ℂ) ⊆ poly n :=
    insert_subset ho (insert_subset hz (singleton_subset_iff.mpr hu))
  have hi : Set.InjOn (fun x : ℂ => x^2) ↑({1,z,u} : Finset ℂ) := by
    intro a ha b hb he
    simp only [mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      simp only [one_pow,show z^2=u from rfl,show u^2=v from rfl] at he <;> grind
  have hnz : 1 ≠ z := fun h => h₁ (by unfold u;rw [←h,one_pow])
  have hzu : z ≠ u := fun h => h₃ (congrArg (fun a => a^2) h)
  have ht : tile u v ⊆ poly n :=
    insert_subset ho (insert_subset hu (singleton_subset_iff.mpr hv))
  have he₀ : excluded 1 u v=tile u v := by simp [excluded]
  have he₁ : u ∈ excluded z u v :=
    mem_image.mpr ⟨1,by simp [tile],mul_one _⟩
  have he₂ : v ∈ excluded z u v :=
    mem_image.mpr ⟨u,by simp [tile],by change u*u=u^2;rw [sq]⟩
  have he₃ : v ∈ excluded u u v := mem_image.mpr ⟨1,by simp [tile],mul_one _⟩
  refine ⟨u,v,?_⟩
  interval_cases k
  · have hw (a) (ha : a ∈ ({1,z,u} : Finset ℂ)) : ({v} : Finset ℂ) ⊆ excluded a u v := by
      rw [singleton_subset_iff]
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · rw [he₀];simp [tile]
      · exact he₂
      exact he₃
    simpa only [card_eq_three.mpr ⟨1,z,u,hnz,h₁.symm,hzu,rfl⟩,card_singleton] using
      basic_piece hp hu hv h₁ h₂ h₃ hb hi (singleton_subset_iff.mpr hv) hw
  · have hb' : ({1,z} : Finset ℂ) ⊆ {1,z,u} := by simp
    have hw (a) (ha : a ∈ ({1,z} : Finset ℂ)) : ({u,v} : Finset ℂ) ⊆ excluded a u v := by
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · rw [he₀];exact subset_insert ..
      exact insert_subset he₁ (singleton_subset_iff.mpr he₂)
    simpa only [card_pair hnz,card_pair h₃] using basic_piece hp hu hv h₁ h₂ h₃
      (hb'.trans hb) (hi.mono hb') (insert_subset hu (singleton_subset_iff.mpr hv)) hw
  have hb' : ({1} : Finset ℂ) ⊆ {1,z,u} := by simp
  have hw (a) (ha : a ∈ ({1} : Finset ℂ)) : tile u v ⊆ excluded a u v := by
    rw [mem_singleton.mp ha,he₀]
  simpa only [card_singleton,show (tile u v).card=3 from
    card_eq_three.mpr ⟨1,u,v,h₁.symm,h₂.symm,h₃,rfl⟩] using
    basic_piece hp hu hv h₁ h₂ h₃ (hb'.trans hb) (hi.mono hb') ht hw

end Library

end CompleteViews

end Directions
