module

public import Directions.NearMinimum.ObservationStabbing

/-!
# Direction records with arbitrary signed homotheties and overlaps
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Views.Spread Observers Dilations
open scoped Classical

variable {P : Finset ℂ} {I : Finset ℕ} {T : ℕ → Tri} {V : ℕ → Finset ℂ}
    {g b h : ℕ}

theorem all_observers (hp : General P) (ht : ∀ i ∈ I, (T i).Proper P)
    (hi : Set.InjOn T ↑I) (hn : 6 ≤ P.card) :
    Sample P I T (available P T) ∧ I.card*P.card ≤ 2*mass I (available P T) := by
  refine ⟨⟨hp,ht,hi,fun _ _ => sdiff_subset,fun _ _ _ h => (mem_sdiff.mp h).2⟩,?_⟩
  unfold mass
  rw [mul_sum,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i h
  have hc := card_le_card (show P ∩ (T i).pts ⊆ (T i).pts from inter_subset_right)
  rw [Tri.card (ht _ h)] at hc
  change P.card ≤ 2*(P \ (T i).pts).card
  have hs := card_sdiff_add_card_inter P (T i).pts
  omega

/-- Any linear number of distinct ordered triangles, with a positive density of
observers and no six points on a conic, give at least order n^(6/5) records. -/
theorem distinct_triangle_records (cfg : Sample P I T V) (hc : NoSix P)
    (hm : I.card*P.card ≤ g*mass I V) (hr : P.card ≤ b*I.card) (hn : 0<P.card) :
    P.card^2 ≤ 4*g^2*(observations I T V).card ∨
    P.card^6 ≤ 2^23*b^4*g^10*(observations I T V).card^5 := by
  rcases cfg.at_density (show Sparse P 2 from hc) hm hr hn with he|he
  · left; linarith only [he]
  right
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hn 2)
  linarith only [he,Nat.mul_le_mul_left (b^4*g^10*(observations I T V).card^5)
    (additive_small cfg.gen hc)]

/-- No upper bound on the number of triangles and no restriction on pairwise
intersections or parallel sides. The stabbing hypothesis is averaged over P. -/
theorem distinct_triangle_directions (hp : General P) (ht : ∀ i ∈ I, (T i).Proper P)
    (hi : Set.InjOn T ↑I) (hn : 6 ≤ P.card) (hr : P.card ≤ b*I.card)
    (hh : 0<h) (hs : Stabbing I T P h) (hc : NoSix P) :
    P.card^16 ≤ 2^83*b^14*(max P.card (lines P).card)^15*h^10 := by
  obtain ⟨cfg,hm⟩ := all_observers hp ht hi hn
  exact (cfg.directions hc hs cfg.uses hm hh (by decide) (le_max_right ..)
    (le_max_left ..) hr (by omega)).trans_eq (by ring)

end Directions
