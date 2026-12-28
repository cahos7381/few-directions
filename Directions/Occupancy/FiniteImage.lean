module

public import Directions.Occupancy.Approximation
public import Directions.Occupancy.UnitGroup
public import Directions.Vendor.Bajnok.Bound

/-!
# Transport Wang's diagonal estimate to arbitrary points on the unit circle

The periodic recurrence proof is due to Yu-jie Wang, Proposition 2.1 of
arXiv:2612.06900, formalized by wispiANt (see Vendor/Bajnok/README.md).
Here we use the complex character and transfer just the unique diagonal case.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Approximation

open Bajnok
open scoped Pointwise

variable {n : ℕ} [NeZero n]

theorem character (n : ℕ) [NeZero n] :
    ∃ χ : Wang.Character n ℂ, ∀ z : ℂ, z ^ n = 1 → ∃ x, χ.f x = z := by
  let ζ := exp (2 * Real.pi * I / n)
  have hp : IsPrimitiveRoot ζ n := isPrimitiveRoot_exp n (NeZero.ne _)
  let f := fun x : ZMod n => ζ ^ x.val
  have hi : Function.Injective f := fun a b h =>
    ZMod.val_injective _ (hp.pow_inj a.val_lt b.val_lt h)
  have hm (x y : ZMod n) : f (x+y) = f x * f y := by
    unfold f
    rw [ZMod.val_add,← pow_add]
    exact (congrArg (fun d => ζ ^ ((x.val+y.val) % d)) hp.eq_orderOf).trans
      (pow_mod_orderOf ζ (x.val+y.val))
  have ht (x : ZMod n) : f x ^ n = 1 := by
    rw [show f x = ζ ^ x.val from rfl, pow_right_comm,hp.pow_eq_one, one_pow]
  refine ⟨⟨f,hi,fun _ => pow_ne_zero _ (hp.ne_zero (NeZero.ne _)),hm,
    by simp [f],ht⟩,fun z hz => ?_⟩
  obtain ⟨i,hi',he⟩ := hp.eq_pow_of_pow_eq_one hz
  exact ⟨(i : ZMod n), by simpa only [f,ZMod.val_natCast,Nat.mod_eq_of_lt hi'] using he⟩

theorem diagonal_bound {X Y : Finset (ZMod n)} {u : ZMod n} (hu : UniqueAt X Y u) :
    X.card + Y.card ≤ (wedge X Y).card + 3 := by
  obtain ⟨χ,_⟩ := character n
  by_contra! h
  obtain ⟨c,w,v,hi,hn,ht,hs,hw,hv,hd⟩ := Wang.reduction χ hu (by omega)
  have := Wang.finish hi hn ht hs hw hv hd
  have := ordinary _ _ _ hu
  have hsub : wedge X Y ⊆ X+Y := by
    intro z hz
    obtain ⟨x,hx,y,hy,_,rfl⟩ := mem_wedge.mp hz
    exact add_mem_add hx hy
  have := card_sdiff_add_card_eq_card hsub
  omega

variable {A : Finset ℂˣ}

/-- The same map takes products to sums and remains injective on all
the original points and all products simultaneously. -/
theorem finite_image (ha : ∀ x ∈ coords A, ‖x‖ = 1) :
    ∃ N : ℕ, 0 < N ∧ ∃ f : ℂˣ → ZMod N, Set.InjOn f (↑(A ∪ A*A) : Set ℂˣ) ∧
      ∀ x ∈ A, ∀ y ∈ A, f (x*y) = f x + f y := by
  classical
  let S := A ∪ A*A
  have hu (x : ℂˣ) (hx : x ∈ A) : ‖(x:ℂ)‖ = 1 := ha _ (mem_coords.mpr hx)
  have hs : ∀ x ∈ coords S, ‖x‖ = 1 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp hx with h | h
    · exact hu _ h
    obtain ⟨a,ha',b,hb,rfl⟩ := mem_mul.mp h
    rw [Units.val_mul,norm_mul,hu _ ha',hu _ hb,one_mul]
  obtain ⟨N,hN,F,hi,ht,hm⟩ := model (coords S) hs
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨χ,hχ⟩ := character N
  have ex (x : ℂˣ) : ∃ u : ZMod N, x ∈ S → χ.f u = F x := by
    by_cases hx : x ∈ S
    · obtain ⟨u,hu'⟩ := hχ _ (ht _ (mem_coords.mpr hx))
      exact ⟨u,fun _ => hu'⟩
    exact ⟨0,fun h => False.elim (hx h)⟩
  choose f hf using ex
  refine ⟨N,hN,f,?_,?_⟩
  · intro x hx y hy he
    exact Units.ext (hi (mem_coords.mpr hx) (mem_coords.mpr hy)
      ((hf x hx).symm.trans ((congrArg χ.f he).trans (hf y hy))))
  intro x hx y hy
  apply χ.inj
  rw [hf _ (mem_union_right _ (mul_mem_mul hx hy)),χ.add,
    hf x (mem_union_left _ hx),hf y (mem_union_left _ hy),Units.val_mul,hm _ _ (hu _ hx) (hu _ hy)]

theorem circle_bound (hu : ∀ x ∈ coords A, ‖x‖ = 1) {z : ℂˣ} (hz : z ∈ A)
    (huniq : ∀ x ∈ A, ∀ y ∈ A, x*y = z*z → x = z ∧ y = z) :
    2*A.card ≤ (restricted A).card + 3 := by
  obtain ⟨N,hN,f,hi,hm⟩ := finite_image hu
  have : NeZero N := ⟨hN.ne'⟩
  let X := A.image f
  have hz' := mem_image_of_mem f hz
  have hia : Set.InjOn f A := hi.mono (coe_subset.mpr (subset_union_left ..))
  have hi' : Set.InjOn f (↑(A*A) : Set ℂˣ) := hi.mono (coe_subset.mpr (subset_union_right ..))
  have hsingle : UniqueAt X X (f z) := by
    refine ⟨hz',hz',?_⟩
    intro x hx y hy he
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have h := hi' (mul_mem_mul hu' hv) (mul_mem_mul hz hz)
      ((hm _ hu' _ hv).trans (he.trans (hm _ hz _ hz).symm))
    obtain ⟨rfl,rfl⟩ := huniq _ hu' _ hv h
    exact ⟨rfl,rfl⟩
  have hs : wedge X X ⊆ (restricted A).image f := by
    intro t ht
    obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_wedge.mp ht
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨_,mul_mem_restricted hu' hv (ne_of_apply_ne f hn),hm _ hu' _ hv⟩
  have hc : X.card = A.card := card_image_of_injOn hia
  have := (card_le_card hs).trans card_image_le
  have := diagonal_bound hsingle
  omega

end Approximation

end Directions
