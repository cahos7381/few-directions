module

public import Lift30.Local.LocalCentered

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Testing a two-sided stationary orbit against its empirical law

The average in the hypothesis is written out as an inverse times a sum
so it is definitionally equal to the real Birkhoff average.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {Ω : Type*} {T S : Ω → Ω}

def orbitPoint (T S : Ω → Ω) (ω : Ω) (i : ℤ) : Ω :=
  if 0 ≤ i then T^[i.toNat] ω else S^[(-i).toNat] ω

theorem orbitPoint_nat (T S : Ω → Ω) (ω : Ω) (n : ℕ) :
    orbitPoint T S ω n = T^[n] ω := by simp [orbitPoint]

theorem orbitPoint_step (hTS : Function.LeftInverse T S) (ω : Ω) (i : ℤ) :
    T (orbitPoint T S ω i) = orbitPoint T S ω (i+1) := by
  rcases le_or_gt 0 i with h|h
  · rw [orbitPoint,orbitPoint,ite_eq_left h,ite_eq_left (by omega),
      show (i+1).toNat = i.toNat+1 from by omega,Function.iterate_succ_apply']
  rw [orbitPoint,ite_eq_right (by omega),show (-i).toNat = (-(i+1)).toNat+1 from by omega,
    Function.iterate_succ_apply',hTS]
  rcases lt_or_eq_of_le (show i+1 ≤ 0 by omega) with h'|h'
  · rw [orbitPoint,ite_eq_right (by omega)]
  simp [h',orbitPoint]

theorem orbitPoint_add_nat (hTS : Function.LeftInverse T S) (ω : Ω) (i : ℤ) (h : ℕ) :
    T^[h] (orbitPoint T S ω i) = orbitPoint T S ω (i+h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply',ih,orbitPoint_step hTS,Nat.cast_succ,add_assoc]

theorem orbitPoint_invariant {K : Type*} {m : Ω → K}
    (hTS : Function.LeftInverse T S) (hinv : ∀ ω, m (T ω) = m ω)
    (ω : Ω) (i : ℤ) : m (orbitPoint T S ω i) = m ω := by
  induction i using Int.induction_on with
  | zero => simp [orbitPoint]
  | succ n ih => rw [← orbitPoint_step hTS,hinv,ih]
  | pred n ih =>
    rw [← hinv (orbitPoint T S ω _),orbitPoint_step hTS,sub_add_cancel,ih]

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem orbitPoint_preserving (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (i : ℤ) : MeasurePreserving (fun ω => orbitPoint T S ω i) μ μ := by
  by_cases hi : 0 ≤ i
  · simp only [orbitPoint,ite_eq_left hi]
    exact hT.iterate _
  simp only [orbitPoint,ite_eq_right hi]
  exact hS.iterate _

theorem StationaryTest.of_average (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (hTS : Function.LeftInverse T S) {f m : Ω → ℝ} (hf : Measurable f) (hm : Measurable m)
    (hinv : ∀ ω, m (T ω) = m ω) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ ω, |f ω| ≤ C) (hb' : ∀ ω, |m ω| ≤ C)
    (ha : ∀ᵐ ω ∂μ, Tendsto (fun H : ℕ => (H:ℝ)⁻¹ *
      ∑ h ∈ Finset.range H, f (T^[h] ω)) atTop (𝓝 (m ω))) :
    StationaryTest μ (fun ω i => f (orbitPoint T S ω i)-m ω) := by
  refine ⟨fun i => (hf.comp (orbitPoint_preserving hT hS i).measurable).sub hm,
    ⟨C+C,add_nonneg hC hC,ae_of_all _ (fun ω i => (abs_sub _ _).trans
      (add_le_add (hb _) (hb' _)))⟩,?_,?_⟩
  · intro i
    refine ⟨_,orbitPoint_preserving hT hS i,ae_of_all _ (fun ω h => ?_)⟩
    rw [orbitPoint_nat,orbitPoint_add_nat hTS,orbitPoint_invariant hTS hinv]
  filter_upwards [ha] with ω hω
  have ht := hω.sub_const (m ω)
  rw [sub_self] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with H hH
  simp only [forwardMean,zero_add,orbitPoint_nat,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,div_eq_inv_mul]
  rw [mul_sub,inv_mul_cancel_left₀ (by positivity : (H:ℝ) ≠ 0)]

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

theorem measurable_empirical_integral {ν : Ω → ProbabilityMeasure K}
    (hν : Measurable ν) (g : C(K,ℝ)) :
    Measurable (fun ω => ∫ x, g x ∂(ν ω : Measure K)) := by
  have hm : Measurable (fun ω => (ν ω : Measure K)) := measurable_subtypeVal.comp hν
  have he (ω : Ω) := integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    (μ := (ν ω : Measure K))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp_rw [he]
  exact ((Measure.measurable_lintegral g.continuous.measurable.ennreal_ofReal).comp hm).ennreal_toReal.sub
    ((Measure.measurable_lintegral g.continuous.measurable.neg.ennreal_ofReal).comp hm).ennreal_toReal

theorem StationaryTest.of_empirical (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S μ μ) (hTS : Function.LeftInverse T S)
    {f : Ω → K} (hf : Measurable f)
    {ν : Ω → ProbabilityMeasure K} (hν : Measurable ν) (hinv : ∀ ω, ν (T ω) = ν ω)
    (ha : ∀ᵐ ω ∂μ, ∀ g : C(K,ℝ), Tendsto (fun H : ℕ => (H:ℝ)⁻¹ *
      ∑ h ∈ Finset.range H, g (f (T^[h] ω))) atTop (𝓝 (∫ x, g x ∂(ν ω : Measure K))))
    (g : C(K,ℝ)) :
    StationaryTest μ (fun ω i => g (f (orbitPoint T S ω i))-
      (∫ x, g x ∂(ν ω : Measure K))) := by
  have hm := measurable_empirical_integral hν g
  refine StationaryTest.of_average hT hS hTS (g.continuous.measurable.comp hf) hm
    (fun ω => by rw [hinv]) (norm_nonneg g) ?_ ?_ (ha.mono fun _ hω => hω g)
  · exact fun ω => by simpa only [Real.norm_eq_abs,Function.comp_apply] using g.norm_coe_le_norm (f ω)
  intro ω
  have hi := norm_integral_le_of_norm_le_const (μ := (ν ω : Measure K))
    (f := g) (C := ‖g‖) (ae_of_all _ g.norm_coe_le_norm)
  simpa [Real.norm_eq_abs,Measure.real] using hi

end Directions.BandGap.Lift
