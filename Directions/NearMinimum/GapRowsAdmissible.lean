module

public import Directions.NearMinimum.GapRowsStencil

/-!
# An admissible start has three distinct parameters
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
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

variable {U' V' H' M' Q' R' : Finset G} {u' v' m' q' : G}
variable (cfg : Config P I T) (c : Duo.Parameters P G)
include cfg

omit cfg in
theorem started (he : e₀ ∈ labels c I T) : (starts c I T e₀).Nonempty := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact ⟨_,mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩,rfl⟩⟩

theorem valid (ha : a' ∈ starts c I T e₀) :
    ∀ v ∈ three e₀, v*a' ∈ points c := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨hj,rfl⟩ := mem_filter.mp hi
  obtain ⟨ha,hb,hc,_⟩ := cfg.proper _ hj
  intro v hv
  simp only [three,profile,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · rw [one_mul];exact mem_image_of_mem _ ha
  · rw [div_mul_cancel];exact mem_image_of_mem _ hb
  rw [div_mul_cancel];exact mem_image_of_mem _ hc

theorem effective (he : e₀ ∈ labels c I T) : (three e₀).card=3 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  obtain ⟨ha,hb,hc,h₁,h₂,h₃⟩ := cfg.proper _ hi
  refine card_eq_three.mpr ⟨1,c.point (T i).b/c.point (T i).a,
    c.point (T i).c/c.point (T i).a,?_,?_,?_,rfl⟩
  · exact fun h => h₁ (c.inj hb ha (div_eq_one.mp h.symm)).symm
  · exact fun h => h₂ (c.inj hc ha (div_eq_one.mp h.symm)).symm
  exact fun h => h₃ (c.inj hb hc (div_left_inj.mp h))

theorem effective_sub (hg : IsFiniteSubgroup H') (hx : points c ⊆ H')
    (he : e₀ ∈ labels c I T) : three e₀ ⊆ H' := by
  obtain ⟨a,ha⟩ := started c he
  intro v hv
  have ht := hg.div_mem (hx (valid cfg c ha v hv)) (hx (starts_sub cfg c ha))
  rwa [mul_div_cancel_right] at ht

theorem other_count (hg : IsFiniteSubgroup H') (hx : points c ⊆ H')
    (he : e₀ ∈ labels c I T) :
    (flock c I T e₀).card ≤ fullSize P.card (H' \ points c).card := by
  have ht := minus_three hg (starts_sub cfg c) hx (effective cfg c he)
    (effective_sub cfg c hg hx he) (fun _ ha => valid cfg c ha)
  rwa [starts_size cfg,points_size] at ht

theorem other_charge (hsq : SquareBound G) (hg : IsFiniteSubgroup H')
    (hx : points c ⊆ H') (ht : H'.card ≤ P.card+2)
    (hs : Last P I D) (hc : (colors P I T).card ≤ D*P.card)
    (he : e₀ ∈ labels c I T) (he₀ : (flock c I T e₀).card<18)
    {e : G × G} (he' : e ∈ (labels c I T).erase e₀) :
    H'.card ≤ (bucket c I T e).card := by
  have hh := other_large cfg c hs hc he he'
  rw [←products_size cfg]
  apply card_le_card
  apply many_products hg hsq ((starts_sub cfg c).trans hx) (supports cfg c e)
  rw [card_sdiff_of_subset hx,points_size,starts_size cfg]
  have := hs.1
  omega


end Board

end CompleteViews

end Directions
