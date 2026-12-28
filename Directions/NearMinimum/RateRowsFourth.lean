module

public import Directions.NearMinimum.RateRowsUnique

/-!
# The fourfold case costs at least two per diagonal product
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

omit [DecidableEq G] in
theorem nontrivial_square (hsq : SquareBound G) (h : 3≤H.card) :
    ∃ u∈H, u*u≠1 := by
  by_contra! hn
  have := hsq H 1 hn
  omega

omit [DecidableEq G] in
theorem shift_output (f : FullShape X W V H) (hu : u∈H) (hw : w∈W) :
    (u*u)*w∈W := by
  obtain ⟨a,ha,x,hx,hn,rfl⟩ := (f.read w).mp hw
  rw [mul_mul_mul_comm]
  exact (f.read _).mpr ⟨_,f.action _ hu _ ha,_,f.action _ hu _ hx,
    by rwa [mul_div_mul_left_eq_div],rfl⟩

theorem four_even (o : Ringed X H) (hsq : SquareBound G) (f : FullShape X W V H)
    (hh : H.card=4) : Even W.card := by
  obtain ⟨u,hu,hn⟩ := nontrivial_square hsq (show 3≤H.card by omega)
  have he : u*u*(u*u)=1 := by
    have ht := (o.roots u).mp hu
    rw [hh,show 4=2+2 by decide,pow_add,sq] at ht
    exact ht
  apply even_paired W ((u*u)*·) (fun _ h => shift_output f hu h)
  · intro a _
    rw [←mul_assoc,he,one_mul]
  exact fun _ _ h => hn (mul_right_cancel (h.trans (one_mul _).symm))

theorem two_lifts (o : Ringed X H) (hsq : SquareBound G) (f : FullShape X W V H)
    (hh : H.card=4) (hz : z∈Directions.missing (powerSet X H.card)) :
    2≤(fiberAt W H.card z).card := by
  obtain ⟨c,hc,rfl⟩ := exists_square_of_missing hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
  obtain ⟨b,hb,hb'⟩ := exists_mem_notMem_of_card_lt_card (show V.card<H.card by rw [f.count,hh];decide)
  have hw : a*(b*a)∈W := (f.read _).mpr
    ⟨a,ha,_,o.acts _ hb _ ha,by rwa [mul_div_cancel_right],rfl⟩
  have he : (a*(b*a))^H.card=a^H.card*a^H.card := by
    rw [mul_pow,mul_pow,(o.roots b).mp hb,one_mul]
  obtain ⟨u,hu,hn⟩ := nontrivial_square hsq (show 3≤H.card by omega)
  refine one_lt_card.mpr ⟨_,mem_filter.mpr ⟨shift_output f hu hw,?_⟩,_,mem_filter.mpr ⟨hw,he⟩,
    fun h => hn (mul_right_cancel (h.trans (one_mul _).symm))⟩
  rw [mul_pow,he,(o.roots _).mp (o.group.mul_mem hu hu),one_mul]

theorem four_count (o : Ringed X H) (hsq : SquareBound G) (f : FullShape X W V H)
    (hh : H.card=4) :
    2*((restricted (powerSet X H.card)).card+(powerSet X H.card * powerSet X H.card).card) ≤
      W.card := by
  rw [count_split o f]
  have ht := card_nsmul_le_sum _ (fun t => (fiberAt W H.card t).card) 2
    (fun t h => two_lifts o hsq f hh h)
  rw [smul_eq_mul] at ht
  rw [←missing_card]
  rw [hh] at ht ⊢
  omega

theorem fourth_rate {X W V H : Finset ℂˣ} (hu : ∀ u∈coords X, ‖u‖=1)
    (f : FullShape X W V H) (hh : H.card=4) (hm : W ≠ X*X) :
    2*X.card≤W.card+8 ∧ Even W.card ∧ 4∣X.card := by
  have o : Ringed X H := ⟨f.group,f.action,roots_group f.group⟩
  obtain ⟨z,hz,hw⟩ := not_subset.mp (show ¬X*X⊆W from
    fun h => hm (Subset.antisymm (subset_prod f) h))
  obtain ⟨c,hc,ht⟩ := unique_missing o square_bound_units f hh hz hw
  have h₁ := Approximation.circle_bound (power_units hu H.card) hc ht
  have h₂ := unique_lower hc ht
  have h₃ := four_count o square_bound_units f hh
  have h₄ := o.cardinal
  rw [hh] at h₁ h₂ h₃ h₄
  exact ⟨by omega,four_even o square_bound_units f hh,by omega⟩

end CompleteViews.Rates

end Directions
