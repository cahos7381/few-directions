/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftRoutine
public import Lift30.Flows.LiftSparse

/-!
# Two nearby labels can pin an entire bounded part of a secant
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Incidence

open MeasureTheory Topology Function Rank
open Directions.LatticeGap

open Directions.ST
variable {τ c : ℤ → ℝ} {A D : Finset ℂ} {l p q : ℂ} {i j k : ℤ} {n r d : ℕ}


def tag (τ c : ℤ → ℝ) (i : ℤ) : ℂ := ⟨τ i,c i⟩

theorem mark_ne (hl : l.re ≠ 0) (hp : Hit l p) (hq : Hit l q)
    (hne : p ≠ q) : q.im ≠ p.im := by
  intro he
  apply hne
  apply Complex.ext _ he.symm
  exact mul_left_cancel₀ hl (sub_left_inj.mp (hp.trans (he.symm.trans hq.symm)))

theorem bounded_link (hi : Hit l (tag τ c i)) (hj : Hit l (tag τ c j))
    (hk : Hit l (tag τ c k)) (hc : c j ≠ c i) (he : j-i ∈ Tail.axis r)
    (ha : |c k| ≤ r) : linked τ c r i (k-i) := by
  right
  refine ⟨j-i,he,?_⟩
  rw [add_sub_cancel,add_sub_cancel]
  refine ⟨hc,ha,?_⟩
  change l.re * τ i - l.im = c i at hi
  change l.re * τ j - l.im = c j at hj
  change l.re * τ k - l.im = c k at hk
  rw [← hi,← hj,← hk]
  ring

theorem pinned (hi : Hit l (tag τ c i)) (hj : Hit l (tag τ c j))
    (hc : c j ≠ c i) (he : j-i ∈ Tail.axis r) (hn : ¬remote τ c r d i)
    (hA : ∀ a ∈ A, Hit l a ∧ |a.im| ≤ r ∧ ∃ k, tag τ c k = a) :
    A.card ≤ 2*d+1 := by
  have hs : A ⊆ (Tail.axis d).image (fun b => tag τ c (i+b)) := by
    intro a ha
    obtain ⟨hk,hb,k,rfl⟩ := hA a ha
    refine mem_image.mpr ⟨k-i,?_,by rw [add_sub_cancel]⟩
    rw [Tail.axis,mem_Icc,← abs_le]
    exact le_of_not_gt fun hh => hn ⟨k-i,hh,bounded_link hi hj hk hc he hb⟩
  exact (card_le_card hs).trans (card_image_le.trans_eq (Tail.size_axis d))

theorem spaced {f : ℂ → ℤ} (hf : ∀ a ∈ A, f a ∈ Tail.axis n)
    (hs : ∀ a ∈ A, ∀ b ∈ A, f b - f a ∈ Tail.axis r → a = b) :
    A.card*r ≤ 2*(n+r)+1 := by
  let g := fun u : ℂ × ℕ => f u.1 + (u.2:ℤ)
  have hi : Set.InjOn g (A ×ˢ range r : Finset (ℂ × ℕ)) := by
    rintro ⟨a,x⟩ hx ⟨b,y⟩ hy he
    obtain ⟨ha,hx⟩ := mem_product.mp hx
    obtain ⟨hb,hy⟩ := mem_product.mp hy
    simp only [g,mem_range] at hx hy he
    have hab := hs a ha b hb (by rw [Tail.axis,mem_Icc]; omega)
    subst b
    exact Prod.ext rfl (by dsimp; omega)
  have hb : (A ×ˢ range r).image g ⊆ Tail.axis (n+r) := by
    intro t ht
    obtain ⟨⟨a,x⟩,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨ha,hx⟩ := mem_product.mp ha
    have h₁ := hf a ha
    simp only [g,Tail.axis,mem_Icc,mem_range] at h₁ hx ⊢
    omega
  simpa only [card_image_of_injOn hi,card_product,card_range,Tail.size_axis] using
    card_le_card hb

end Directions.BandGap.Lift.Incidence
