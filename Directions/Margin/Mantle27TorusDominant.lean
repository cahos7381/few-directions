module

public import Directions.Margin.Mantle27TorusAux

/-!
# A positive first sign is forced beyond twenty-four points
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad

variable (Q : Quad) {m : ℕ} {v : ℂ} {S : Finset (ℂ × ℂ)}

theorem anchor_reduce (hm : 0 < m) (hm' : Even m) (hv : v ≠ 0)
    (hs : Scaled S Prod.fst Prod.snd (2*m) 1 v)
    (he : ∀ p ∈ S, Q.Holds p.1 p.2)
    (hc : 24 < S.card) :
    ∃ t : ℂ, Sign t ∧ ∀ p ∈ S, Q.Holds (p.1^m*p.1) (t*(v*p.2)^m*p.2) := by
  obtain ⟨g,hg⟩ := Q.auxiliaries hm hm' hv hs he
  have hx (p) (hp : p ∈ S) : p.1 ∈ Directions.roots (2*m) := by
    simpa only [one_mul] using (hs p hp).1
  have hn (p) (hp : p ∈ S) : p.1 ≠ 0 := unit_ne (roots_unit (by omega) (hx p hp))
  have hy (p) (hp : p ∈ S) : p.2 ≠ 0 :=
    right_ne_zero_of_mul (unit_ne (roots_unit (by omega) (hs p hp).2))
  have ht (p) (hp : p ∈ S) : Sign ((v*p.2)^m) := Polar.half_sign hm (hs p hp).2
  let U := S.filter (fun p => p.1^m = 1)
  let V := S.filter (fun p => ¬p.1^m = 1)
  have hV : V.card ≤ 16 := by
    obtain ⟨t,ht,T,hT,hn',ht'⟩ := larger (T:=V) (fun p => (v*p.2)^m)
      (fun p hp => ht p (mem_filter.mp hp).1)
    have hts : T ⊆ S := hT.trans (filter_subset ..)
    have hneg : T.card ≤ 8 := by
      apply Q.negative_test (Q.aux_degree g hv ht) (fun p hp => hn p (hts hp))
        (fun p hp => he p (hts hp))
      intro p hp
      have hl := hg p (hts hp)
      have hm' := (Polar.half_sign hm (hx p (hts hp))).resolve_left (mem_filter.mp (hT hp)).2
      rwa [ht' p hp,hm',neg_one_mul] at hl
    omega
  obtain ⟨t,h₁,T,hT,hn',ht'⟩ := larger (T:=U) (fun p => (v*p.2)^m)
    (fun p hp => ht p (mem_filter.mp hp).1)
  have hts : T ⊆ S := hT.trans (filter_subset ..)
  have hcard : U.card+V.card=S.card :=
    card_filter_add_card_filter_not (s:=S) (fun p => p.1^m = 1)
  have hpos : Q.aux g hv t = Q.poly := by
    apply Q.positive_test (Q.aux_degree g hv h₁) (fun p hp => hn p (hts hp))
      (fun p hp => hy p (hts hp)) (fun p hp => he p (hts hp)) _ (by omega)
    intro p hp
    have hl := hg p (hts hp)
    rwa [ht' p hp,(mem_filter.mp (hT hp)).2,one_mul] at hl
  refine ⟨t,h₁,?_⟩
  intro p hp
  rw [Holds,Q.aux_eq h₁ (ht p hp) hpos,mul_left_comm,hg p hp]

end Dyadic.Quad

end Directions.Biquad
