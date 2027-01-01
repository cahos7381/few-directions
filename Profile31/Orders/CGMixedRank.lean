/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.RankGroup

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

open Real

variable {u : ℂ}

/-- A nontorsion element and independent multipliers over a field containing it.
All multipliers may be products of arbitrary height ratios from the template. -/
theorem relative_rank_lower (he : ∀ z ∈ T, z.2 ≠ 0)
    (hn : ∃ p ∈ T, ∃ z ∈ T, ∃ w ∈ T, determinant p z w ≠ 0)
    (q : Fin d → ℂ) {K : IntermediateField ℚ ℂ}
    (hq : AlgebraicIndependent K q) (hm : ∀ i, q i ∈ heightGroup T)
    (hu : u ∈ heightGroup T) (hi : Infinite u) (hk : u ∈ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℂ, 2 ≤ A.card →
      c * (A.card:ℝ)^(d+1) ≤ (excess A T:ℝ)^(d+1)*(1+log (1+A.card:ℝ)) := by
  obtain ⟨M,hM,hact⟩ := MixedRank.uniform he hm hu
  obtain ⟨c,hc,h⟩ := MixedRank.affine hq hk (MixedRank.nonzero he hu) hi 1
  refine ⟨c/(M:ℝ)^(d+1), by positivity, fun A ha => ?_⟩
  obtain ⟨t,ht,hs⟩ := Dimension.translation ha he hn
  have he' : excess A T ≤ M*excess A T := Nat.le_mul_of_pos_left _ hM
  obtain ⟨hb,hg⟩ := hact A ha
  have hh := h ha (hs.mono (Nat.mul_le_mul_left 4 he')) ht hb (by rw [one_mul]; exact hg)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine hh.trans_eq ?_
  rw [Nat.cast_mul, mul_pow]
  ring

/-- A nontorsion algebraic height product forces the additional logarithmic power.
The case d=0 is included. -/
theorem mixed_rank_lower (he : ∀ z ∈ T, z.2 ≠ 0)
    (hn : ∃ p ∈ T, ∃ z ∈ T, ∃ w ∈ T, determinant p z w ≠ 0)
    (q : Fin d → ℂ) (hq : AlgebraicIndependent ℚ q) (hm : ∀ i, q i ∈ heightGroup T)
    (hu : u ∈ heightGroup T) (hi : Infinite u) (ha : IsAlgebraic ℚ u) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℂ, 2 ≤ A.card →
      c * (A.card:ℝ)^(d+1) ≤ (excess A T:ℝ)^(d+1)*(1+log (1+A.card:ℝ)) := by
  let K := IntermediateField.adjoin ℚ ({u} : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  exact relative_rank_lower he hn q (hq.extendScalars K) hm hu hi
    (IntermediateField.mem_adjoin_simple_self ℚ u)

end ComplexGap


end Directions.Critical
