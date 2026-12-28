module

public import Directions.NearMinimum.TriangleMaximizers
public import Directions.Occupancy.FiniteImage

/-!
# One-sided removal in Wang's unique diagonal bound

Uses the project transfer of the result of Yu-jie Wang, Proposition 2.1,
via the imported formalization by wispiANt. See Vendor/Bajnok/README.md.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Rates

open scoped Classical Pointwise
open Board
variable {G : Type*} [CommGroup G] [DecidableEq G] {p q s g k n m d r t K B : ℕ}
    {A W X V H Y U R F M N : Finset G} {a b x y z u v w : G}

open Bajnok Approximation
variable {S T : Finset ℂˣ} {c : ℂˣ}

theorem one_side (hu : ∀ x ∈ coords S, ‖x‖ = 1) (hs : T ⊆ S) (hz : c ∈ T)
    (huniq : ∀ x ∈ S, ∀ y ∈ T, x*y = c*c → x = c ∧ y = c) :
    S.card+T.card ≤ (restricted S).card+3 := by
  obtain ⟨N,hN,f,hi,hm⟩ := finite_image hu
  have : NeZero N := ⟨hN.ne'⟩
  let X := S.image f
  let Y := T.image f
  have hia : Set.InjOn f S := hi.mono (coe_subset.mpr (subset_union_left ..))
  have hi' : Set.InjOn f (↑(S*S) : Set ℂˣ) := hi.mono (coe_subset.mpr (subset_union_right ..))
  have hsingle : UniqueAt X Y (f c) := by
    refine ⟨mem_image_of_mem f (hs hz),mem_image_of_mem f hz,?_⟩
    intro x hx y hy he
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have h := hi' (mul_mem_mul hu' (hs hv)) (mul_mem_mul (hs hz) (hs hz))
      ((hm _ hu' _ (hs hv)).trans (he.trans (hm _ (hs hz) _ (hs hz)).symm))
    obtain ⟨rfl,rfl⟩ := huniq _ hu' _ hv h
    exact ⟨rfl,rfl⟩
  have hsub : wedge X Y ⊆ (restricted S).image f := by
    intro t ht
    obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_wedge.mp ht
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨_,mul_mem_restricted hu' (hs hv) (ne_of_apply_ne f hn),
      hm _ hu' _ (hs hv)⟩
  have hc : X.card=S.card := card_image_of_injOn hia
  have hd : Y.card=T.card := card_image_of_injOn (hia.mono hs)
  have := (card_le_card hsub).trans card_image_le
  have := diagonal_bound hsingle
  omega

theorem circle_missing (hu : ∀ x ∈ coords S, ‖x‖ = 1) (hm : (Directions.missing S).Nonempty) :
    2*S.card ≤ (restricted S).card+4 ∧ 2*S.card ≤ (S*S).card+2 := by
  constructor
  · obtain ⟨d,hd⟩ := hm
    obtain ⟨z,hz,rfl⟩ := exists_square_of_missing hd
    let B := S.filter (fun t => t*t=z*z)
    have hh : B.card ≤ 2 := square_bound_units _ _ (fun _ h => (mem_filter.mp h).2)
    have h₀ : z∈B := mem_filter.mpr ⟨hz,rfl⟩
    let T := S \ B.erase z
    have hs : T ⊆ S := sdiff_subset
    have hc := card_sdiff_add_card_eq_card
      (show B.erase z ⊆ S from (erase_subset ..).trans (filter_subset ..))
    rw [card_erase_of_mem h₀] at hc
    have hz' : z∈T := mem_sdiff.mpr ⟨hz,by simp⟩
    have hk := one_side hu hs hz' (by
      intro x hx y hy he
      have h := eq_of_missing hx (hs hy) (show x*y∈Directions.missing S by rwa [he])
      have h₁ : y=z := by
        by_contra hn
        exact (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hs hy,h ▸ he⟩⟩)
      exact ⟨h.trans h₁,h₁⟩)
    unfold T at hk
    omega
  obtain ⟨u,hu'⟩ := hm
  obtain ⟨z,hz,rfl⟩ := exists_square_of_missing hu'
  have he : 1 ∈ translate z⁻¹ S := mem_translate_iff.mpr ⟨z,hz,inv_mul_cancel _⟩
  have h₁ : 1 ∈ Directions.missing (translate z⁻¹ S) := by
    apply mem_sdiff.mpr
    refine ⟨by simpa using mul_mem_mul he he,?_⟩
    intro h
    obtain ⟨x,hx,y,hy,hn,he'⟩ := mem_restricted.mp h
    obtain ⟨a,ha,rfl⟩ := mem_translate_iff.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_translate_iff.mp hy
    apply hn
    have ht : a*b=z*z := by
      rw [mul_mul_mul_comm,←mul_inv_rev] at he'
      exact inv_mul_eq_one.mp he' |>.symm
    exact congrArg (z⁻¹ * ·) (eq_of_missing ha hb (by rwa [ht]))
  have hu := Energy.full_lower square_bound_units he h₁
  rw [card_translate,←translate_mul,mul_comm S,←translate_mul,card_translate,card_translate] at hu
  exact hu

end CompleteViews.Rates

end Directions
