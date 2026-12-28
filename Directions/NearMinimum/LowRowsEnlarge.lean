module

public import Directions.NearMinimum.LowRowsBuild

/-!
# Completing a six-point configuration with part of an outer orbit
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

theorem companion (hh : 0<h) (hm : 0<m) (hmh : m∣h) :
    ∃ Y, Y⊆poly (2*h) ∧ Disjoint (poly h) Y ∧ Y.card=m ∧
      ∀ a∈poly m, ∀ p∈Y, a*p∈Y := by
  have hd : 0<2*h := by omega
  have hs := divides hh hd (dvd_mul_left h 2)
  have hm' := divides hm hh hmh
  obtain ⟨c,hc,hc'⟩ := exists_mem_notMem_of_card_lt_card
    (show (poly h).card<(poly (2*h)).card by rw [card_roots hh,card_roots hd];omega)
  refine ⟨(poly m).image (c * ·),?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mul_mem_roots hd hc (hs (hm' hx))
  · apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hq := mul_mem_roots hh hy (inv_mem_roots hh (hm' hx))
    exact hc' (by rwa [mul_inv_cancel_right₀ (unit_ne (roots_unit hm hx))] at hq)
  · rw [card_image_of_injective _ (mul_right_injective₀ (unit_ne (roots_unit hd hc))),card_roots hm]
  intro a ha p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨a*x,mul_mem_roots hm ha hx,by ac_rfl⟩

theorem complete_six (hh : 0<h) (hs : X⊆poly h) (ha : ∀ a∈A, (shapeRow u v a).Proper X)
    (hx : X.card=6) (hr : A.card=r)
    (hc : ∀ a∈A, ∀ p∈X, p∉(shapeRow u v a).pts → a*p∈W) (hw : W.card=3)
    (hm : 0<m) (hdv : m∣h) (hm' : A⊆poly m)
    (hn : 6≤n) (hl : n≤m+6) (hk : m+3≤k) : r∈feasibleRows n k := by
  obtain ⟨Y,hy,hxy,hcount,hmul⟩ := companion hh hm hdv
  obtain ⟨B,hb,hb'⟩ := exists_subset_card_eq (show n-6≤Y.card by omega)
  have hd : 0<2*h := by omega
  have hd' : Disjoint X B := hxy.mono hs hb
  have h₁ : X∪B ⊆ poly (2*h) :=
    union_subset (hs.trans (divides hh hd (dvd_mul_left h 2))) (hb.trans hy)
  have h₂ (a) (he : a∈A) := widen (ha a he) (subset_union_left (s₂:=B))
  apply product_example hd h₁ h₂ _ hr (W:=W∪Y)
  · intro a he p hp he'
    rcases mem_union.mp hp with h|h
    · exact mem_union_left _ (hc _ he _ h he')
    exact mem_union_right _ (hmul a (hm' he) p (hb h))
  · exact (card_union_le W Y).trans (by omega)
  rw [card_union_of_disjoint hd']
  omega

end Library

end CompleteViews

end Directions
