module

public import Addenda.Asymptotics.Burst29List

/-!
# Local gap complexity from a single neighborhood count

A window contains r gaps avoiding all integer relations of prescribed
bounded height up to a fixed margin. The number of pairs at exceptional
centers is less than any prescribed fraction of n squared. A second
result treats the finite-list obstruction for rank intervals.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Burst

open scoped Classical

end Directions.BandGap.Escape28.Clock.Burst

namespace Directions

open BandGap.Escape28.Clock BandGap.Escape28.Clock.Burst
open scoped Classical

/-- A center is eligible when at most H distinct slopes, counting the
center itself, are within one rescaled unit. For all but fewer than
n²/q eligible long pairs, the window contains r gaps whose nontrivial
integer combinations of height at most L stay at least 1/K from zero. -/
theorem jamison_escape_gap_independence (r H : ℕ) {B D L q : ℕ}
    (hl : 0 < L) (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) :
    ∃ M K N : ℕ, 0 < M ∧ 0 < K ∧
    ∀ P : Finset ℂ, Wiring.Regular P →
      (∀ x ∈ P, |x.re| ≤ B ∧ |x.im| ≤ B) →
      N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ μ : ℝ, 0 < μ → μ ≤ B*(P.card:ℝ) →
      ∀ E ⊆ Sectors.pairs P, P.card^2 ≤ q*E.card →
        (∀ e ∈ E, 1/(B:ℝ) ≤ e.2.re-e.1.re ∧ |slope e.1 e.2| ≤ B ∧
          ((slopeSet P).filter fun d => |μ*(d-slope e.1 e.2)| ≤ 1).card ≤ H) →
        ∃ e ∈ E, ∃ p : Fin r → ℕ,
          (∀ j, p j+1 < (slopeSet P).card ∧ tick P e.1 e.2 ≤ p j+M ∧
            p j < tick P e.1 e.2+M) ∧
          ∀ m : Fin r → ℤ, (∀ j, |m j| ≤ (L:ℤ)) → (∃ j, m j ≠ 0) →
            1 ≤ (K:ℝ)*|∑ j, (m j:ℝ)*(μ*(dir (slopeSet P) (p j+1)-dir (slopeSet P) (p j)))| := by
  obtain ⟨M,K,N,hM,hK,_,h⟩ := independent H r hl hd hb hq
  refine ⟨M,K,N,hM,hK,fun P hp hP hn hm hc μ hμ hμ' E hs hg he => ?_⟩
  change ∃ e ∈ E, Found (slopeSet P) μ (angle e) r L M K
  by_contra! hu
  apply (not_lt_of_ge hg)
  apply h P hp hP hn hm hc μ hμ hμ'
  intro e hx
  refine ⟨⟨hs hx,?_⟩,(he e hx).2.1,(he e hx).2.2,hu e hx⟩
  rw [show 4*τ B = 1/(B:ℝ) by unfold τ; field_simp]
  exact (he e hx).1

/-- Every list of r real values misses linearly many successive gaps.
There is no lower bound on a gap or on a proposed value. -/
theorem jamison_escape_gap_list (r H : ℕ) {B D q : ℕ}
    (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) :
    ∃ K N : ℕ, 2 ≤ K ∧ ∀ P : Finset ℂ, Wiring.Regular P →
      (∀ x ∈ P, |x.re| ≤ B ∧ |x.im| ≤ B) →
      N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ μ : ℝ, 0 < μ → μ ≤ B*(P.card:ℝ) →
      ∀ a b : ℕ, b < (slopeSet P).card →
      ∀ E ⊆ Sectors.pairs P, P.card^2 ≤ q*E.card →
        (∀ e ∈ E, 1/(B:ℝ) ≤ e.2.re-e.1.re ∧ |slope e.1 e.2| ≤ B ∧
          ((slopeSet P).filter fun d => |μ*(d-slope e.1 e.2)| ≤ 1).card ≤ H ∧
          a ≤ tick P e.1 e.2 ∧ tick P e.1 e.2 ≤ b) →
        ∀ g : Fin r → ℝ, P.card ≤ K*((Ico a b).filter fun i =>
          ∀ j, 1 < (K:ℝ)*|μ*(dir (slopeSet P) (i+1)-dir (slopeSet P) i)-g j|).card := by
  obtain ⟨K,N,hk,h⟩ := Burst.dispersed r H hd hb hq
  refine ⟨K,N,hk,fun P hp hP hn hm hc μ hμ hμ' a b _ E hs hg he =>
    h P hp hP hn hm hc μ hμ hμ' a b E hg (fun e hx => ⟨⟨hs hx,?_⟩,(he e hx).2⟩)⟩
  rw [show 4*τ B = 1/(B:ℝ) by unfold τ; field_simp]
  exact (he e hx).1

end Directions
