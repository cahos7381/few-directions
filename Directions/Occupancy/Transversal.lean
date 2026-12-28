module

public import Directions.Occupancy.Progression

/-!
# A small signed product set in the reduced group is a transversal

Here e is the nontrivial involution. The hypotheses exclude subgroups
of small expansion. The interval alternative is impossible because one
of its negative squares lies beyond the last product.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace TwoAtom

variable {G : Type*} [CommGroup G] [DecidableEq G]
variable {U A : Finset G} {e d u : G} {i k : ℕ}

theorem product_lower (hu : IsFiniteSubgroup U) (ha : A ⊆ U) (h1 : 1 ∈ A)
    (he : Expands U A) (ht : 2*A.card ≤ U.card) :
    2*A.card ≤ (A*A).card + 1 := by
  by_cases hm : U ⊆ A*A
  · have := card_le_card hm
    omega
  obtain ⟨x, hx, hn⟩ := not_subset.mp hm
  have hA : ∀ x ∈ A, x ∈ hu.subgroup := fun _ h => ha h
  have hgap : ∃ v ∈ hu.subgroup, v ∉ A*A := ⟨x, hx, hn⟩
  obtain ⟨H, hh, hmin⟩ := Atom.subgroup_atom h1 hA hgap
  have hle := hmin.least _ ⟨⟨1,h1⟩, hA, hgap⟩
  have hsub : H ⊆ U := fun _ h => hmin.sub _ h
  have hp : ¬ U ⊆ H := by
    obtain ⟨z, hz, hn'⟩ := hmin.gap
    exact fun h => hn' (subset_mul_right _ h1 (h hz))
  by_cases ht : 2 ≤ H.card
  · have := he H hsub hh ht hp
    omega
  have := card_le_card (subset_mul_left A hh.one_mem)
  omega

theorem involution_index (hu : IsFiniteSubgroup U) (hd : d ∈ U) (hg : Generates U {1,d})
    (hn : e ≠ 1) (he : e*e = 1) (hk : k < U.card) (hv : d^k = e) : 2*k = U.card := by
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => hn (by rw [← hv, h, pow_zero]))
  have hpow : d^(2*k) = 1 := by rw [two_mul, pow_add, hv, he]
  have hzero (j : ℕ) (hj : j < U.card) (hj' : d^j = 1) : j = 0 :=
    power_injective hu hd hg (mem_range.mpr hj) (mem_range.mpr (by omega))
      (hj'.trans (pow_zero _).symm)
  rcases lt_trichotomy (2*k) U.card with h | h | h
  · have := hzero _ h hpow; omega
  · exact h
  have hx : d^(2*k-U.card) = 1 := by
    have hh := congrArg (d ^ ·) (Nat.sub_add_cancel h.le)
    rwa [pow_add, power_card hu hd, mul_one, hpow] at hh
  have := hzero _ (by omega) hx
  omega

theorem neg_square_index (hp : A = (range A.card).image (fun i : ℕ => d^i * u))
    (hc : ∀ x ∈ A, e * (x*x) ∈ A*A) (hi : i < A.card) :
    ∃ j : ℕ, j+1 < 2*A.card ∧ d^j = e * d^(2*i) := by
  have hi' : d^i * u ∈ A := hp.symm.subset (mem_image_of_mem _ (mem_range.mpr hi))
  obtain ⟨x,hx,y,hy,he⟩ := mem_mul.mp (hc _ hi')
  obtain ⟨s,hs,rfl⟩ := mem_image.mp (hp.subset hx)
  obtain ⟨t,ht,rfl⟩ := mem_image.mp (hp.subset hy)
  refine ⟨s+t, by have := mem_range.mp hs; have := mem_range.mp ht; omega, ?_⟩
  apply mul_right_cancel (b := u*u)
  rw [pow_add, two_mul, pow_add, mul_assoc e]
  rwa [mul_mul_mul_comm (d^s) (d^t), mul_mul_mul_comm (d^i) (d^i)]

theorem signed_size (hu : IsFiniteSubgroup U) (ha : A ⊆ U) (h1 : 1 ∈ A)
    (he : Expands U A) (ht : 2*A.card ≤ U.card) (hl : (A*A).card < 2*A.card)
    (hn : e ≠ 1) (he' : e*e = 1) (hc : ∀ x ∈ A, e*(x*x) ∈ A*A) :
    U.card = 2*A.card := by
  have hp := card_pos.mpr (show A.Nonempty from ⟨1,h1⟩)
  have hne : e ∈ A*A := by simpa using hc 1 h1
  have h2 : 2 ≤ A.card := by
    by_contra! hh
    have hs : A ⊆ {1} := fun _ h => mem_singleton.mpr (card_le_one.mp (by omega) _ h _ h1)
    have := mul_subset_mul hs hs hne
    simp [hn] at this
  by_contra hbad
  have hv : Valid U A A := ⟨h2, ha, by omega⟩
  obtain ⟨d, hd, hg, u, _, hu'⟩ := interval hu ha h1 hv (by omega) he
  obtain ⟨k, hk, hpow⟩ := neg_square_index hu'.symm hc hp
  rw [Nat.mul_zero, pow_zero, mul_one] at hpow
  have hindex := involution_index hu hd hg hn he' (by omega) hpow
  let i := (k-1)/2
  obtain ⟨j, hj, hj'⟩ := neg_square_index (i := i) hu'.symm hc (by unfold i; omega)
  rw [← hpow, ← pow_add] at hj'
  have heq := power_injective hu hd hg (mem_range.mpr (by omega : j < U.card))
    (mem_range.mpr (by unfold i; omega : k+2*i < U.card)) hj'
  unfold i at *
  omega

end TwoAtom

end Directions
