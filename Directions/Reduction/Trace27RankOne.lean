module

public import Directions.Reduction.Trace27Weight

/-!
# Rank-one mixed moments force a realized multiple at least one
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {Z : Ω → Measure ℝ} {γ ν : Measure ℝ} {L : ℝ}

/-- Second moments for a random finite measure, with integrability recorded
explicitly to avoid interpreting an undefined real integral as zero. -/
def SecondMoments (P : Measure Ω) (Z : Ω → Measure ℝ) (γ : Measure ℝ) : Prop :=
  ∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t →
    Integrable (fun ω => (Z ω).real s * (Z ω).real t) P ∧
    (∫ ω, (Z ω).real s * (Z ω).real t ∂P) = γ.real s * γ.real t

theorem scalar_rank_one {X Y : Ω → ℝ} {a b : ℝ}
    (hx : Integrable (fun ω => X ω * X ω) P)
    (hy : Integrable (fun ω => Y ω * Y ω) P)
    (hz : Integrable (fun ω => X ω * Y ω) P)
    (hxx : (∫ ω, X ω * X ω ∂P) = a * a)
    (hyy : (∫ ω, Y ω * Y ω ∂P) = b * b)
    (hxy : (∫ ω, X ω * Y ω ∂P) = a * b) :
    ∀ᵐ ω ∂P, X ω * b = Y ω * a := by
  let f := fun ω => b^2 * (X ω * X ω) + a^2 * (Y ω * Y ω) - (2*a*b) * (X ω * Y ω)
  have hi : Integrable f P := (((hx.const_mul _).add (hy.const_mul _)).sub (hz.const_mul _))
  have hsq (ω : Ω) : f ω = (X ω * b - Y ω * a) ^ 2 := by dsimp [f]; ring
  have hpos : 0 ≤ᵐ[P] f := ae_of_all _ fun ω => (hsq ω).symm ▸ sq_nonneg _
  have he : (∫ ω, f ω ∂P) = 0 := by
    unfold f
    have hsum : Integrable (fun ω => b ^ 2 * (X ω * X ω) + a ^ 2 * (Y ω * Y ω)) P :=
      (hx.const_mul _).add (hy.const_mul _)
    rw [MeasureTheory.integral_sub hsum (hz.const_mul _)]
    rw [MeasureTheory.integral_add (hx.const_mul _) (hy.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, hxx, hyy, hxy]
    ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hpos hi).mp he] with ω h
  change f ω = 0 at h
  rw [hsq, sq_eq_zero_iff, sub_eq_zero] at h
  exact h

theorem ext_rational [IsFiniteMeasure γ] [IsFiniteMeasure ν]
    (h : ∀ q : ℚ, γ.real (Iic (q : ℝ)) = ν.real (Iic (q : ℝ))) : γ = ν := by
  apply Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ => Iic (n : ℝ))
    (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat) Real.isPiSystem_Iic_rat
  · rw [iUnion_eq_univ_iff]
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hn.le⟩
  · intro n
    exact mem_iUnion.mpr ⟨(n : ℚ), by simp⟩
  · intro n
    exact measure_ne_top _ _
  · intro s hs
    obtain ⟨q, hq⟩ := mem_iUnion.mp hs
    rw [mem_singleton_iff.mp hq]
    exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp (h q)

theorem rank_one [IsFiniteMeasure γ] [∀ ω, IsFiniteMeasure (Z ω)]
    (hm : 0 < mass γ) (h : SecondMoments P Z γ) :
    ∀ᵐ ω ∂P, ∃ a : NNReal, Z ω = a • γ ∧ (a : ℝ) = mass (Z ω) / mass γ := by
  have hc : ∀ᵐ ω ∂P, ∀ q : ℚ,
      (Z ω).real (Iic (q : ℝ)) * mass γ = mass (Z ω) * γ.real (Iic (q : ℝ)) := by
    apply ae_all_iff.mpr
    intro q
    obtain ⟨hx, hxx⟩ := h (Iic q) (Iic q) measurableSet_Iic measurableSet_Iic
    obtain ⟨hy, hyy⟩ := h univ univ MeasurableSet.univ MeasurableSet.univ
    obtain ⟨hz, hxy⟩ := h (Iic q) univ measurableSet_Iic MeasurableSet.univ
    exact scalar_rank_one hx hy hz hxx hyy hxy
  filter_upwards [hc] with ω hω
  let a : NNReal := ⟨mass (Z ω) / mass γ, div_nonneg (mass_pos _) hm.le⟩
  refine ⟨a, ext_rational ?_, rfl⟩
  intro q
  rw [measureReal_nnreal_smul_apply, show (a : ℝ) = mass (Z ω) / mass γ from rfl]
  field_simp
  exact hω q


theorem exists_large_mass [IsProbabilityMeasure P] {Q : Ω → Prop}
    (h : SecondMoments P Z γ) (hq : ∀ᵐ ω ∂P, Q ω) :
    ∃ ω, Q ω ∧ mass γ ≤ mass (Z ω) := by
  by_contra! hh
  have hlt : ∀ᵐ ω ∂P, mass (Z ω) < mass γ := hq.mono hh
  let f := fun ω => mass γ * mass γ - mass (Z ω) * mass (Z ω)
  have hpos : ∀ᵐ ω ∂P, 0 < f ω := by
    filter_upwards [hlt] with ω hw
    exact sub_pos.mpr (mul_self_lt_mul_self (mass_pos _) hw)
  obtain ⟨h₀, h₁⟩ := h univ univ MeasurableSet.univ MeasurableSet.univ
  have hi : Integrable f P := (integrable_const _).sub h₀
  have he : ∫ ω, f ω ∂P = 0 := by
    unfold f mass
    rw [MeasureTheory.integral_sub (integrable_const _) h₀, h₁, integral_const, probReal_univ,
      one_smul, sub_self]
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hpos.mono fun _ hw => hw.le) hi).mp he
  obtain ⟨ω, hw, hw'⟩ := (hpos.and hz).exists
  exact hw.ne' hw'

theorem exists_large_multiple [IsProbabilityMeasure P] [IsFiniteMeasure γ]
    [∀ ω, IsFiniteMeasure (Z ω)] {Q : Ω → Prop}
    (hm : 0 < mass γ) (h : SecondMoments P Z γ) (hq : ∀ᵐ ω ∂P, Q ω) :
    ∃ ω, Q ω ∧ ∃ a : NNReal, 1 ≤ (a : ℝ) ∧ Z ω = a • γ := by
  obtain ⟨ω, ⟨hw, a, he, ha⟩, hlarge⟩ := exists_large_mass h (hq.and (rank_one hm h))
  exact ⟨ω, hw, a, ha.symm ▸ (one_le_div hm).mpr hlarge, he⟩

/-- A realized scalar multiple need only satisfy the interval tests almost
surely. No measurable family of minimizing submeasures is required. -/
theorem mixed_contradiction [IsProbabilityMeasure P] [IsFiniteMeasure γ]
    [NullSingletonClass γ] [∀ ω, IsFiniteMeasure (Z ω)]
    (hd : 0 < radius γ) (hm : MinAtZero γ) (hl : L ≤ 3 / 2 * radius γ)
    (h : SecondMoments P Z γ) (ht : ∀ᵐ ω ∂P, IntervalTests L (Z ω)) : False := by
  obtain ⟨ω, hw, a, ha, he⟩ := exists_large_multiple (mass_pos_of_radius hd) h ht
  rw [he] at hw
  exact no_multiple_tests hd hm hl ha hw

end Trace
end Directions
