module

public import Directions.Rigidity.Mantle27DiscFatou

/-!
# Continuity is unnecessary at the support for the equilibrium inequalities
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


namespace Disc

open Real Metric
variable {μ ν ρ : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {B r t R c C e : ℝ} {z w a : ℂ} {F : ℂ → ℂ} {K D : Set ℂ} {u g : ℂ → ℝ}

open BandGap

theorem BoundedMass.lower_regular (h : BoundedMass ν)
    (hz : ∀ r : ℝ, 0 < r → e ≤ probe r ν z) : RegularAt ν z ∧ e ≤ potential ν z := by
  have hu := h.loss_le hz
  have hp : ∀ᵐ w ∂ν, z ≠ w := by
    filter_upwards [ae_lt_top (fullLoss_measurable z)
      (hu.trans_lt ENNReal.ofReal_lt_top).ne] with w hw
    intro he
    rw [fullLoss,ite_eq_left he] at hw
    exact lt_irrefl _ hw
  let g := fun w => Frost.cutoff 1 ‖z-w‖
  have hn : 0 ≤ᵐ[ν] g := hp.mono (fun _ hw =>
    Frost.cutoff_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr hw)))
  have he : fullLoss z =ᵐ[ν] (fun w => ENNReal.ofReal (g w)) :=
    hp.mono fun _ hw => by rw [fullLoss,ite_eq_right hw]
  rw [lintegral_congr_ae he] at hu
  have hi : Integrable g ν := by
    refine ⟨?_,(hasFiniteIntegral_iff_ofReal hn).mpr (hu.trans_lt ENNReal.ofReal_lt_top)⟩
    apply Measurable.aestronglyMeasurable
    unfold g Frost.cutoff
    fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (hz 1 zero_lt_one))] at hu
  have hid := h.clipped_int zero_lt_one z
  have hh : Integrable (kernel z) ν := (hid.sub hi).congr
    (ae_of_all _ fun _ => sub_sub_cancel ..)
  refine ⟨⟨hh,hp⟩,?_⟩
  change (∫ w, clipped 1 z w - kernel z w ∂ν) ≤ probe 1 ν z - e at hu
  rw [integral_sub hid hh] at hu
  unfold probe at hu
  unfold potential
  linarith only [hu]

omit [IsFiniteMeasure ν] in
theorem Optimum.regular_live [IsProbabilityMeasure ν] (h : Optimum K ν e)
    (hz : z ∈ live ν) : RegularAt ν z ∧ e ≤ potential ν z :=
  h.bounded.lower_regular (h.lower_live hz)

omit [IsFiniteMeasure ν] in
theorem Optimum.regular [IsProbabilityMeasure ν] (h : Optimum K ν e)
    (z : ℂ) : RegularAt ν z := by
  by_cases hz : z ∈ live ν
  · exact (h.regular_live hz).1
  exact h.bounded.off_K_regular (live_ae ν) (live_closed ν) hz

theorem inLimit.le (h : inLimit ν e z) (hb : BoundedMass ν) (hz : RegularAt ν z) :
    potential ν z ≤ e := by
  by_contra! hn
  obtain ⟨r,hr,hh⟩ := h _ (sub_pos.mpr hn)
  rw [add_sub_cancel] at hh
  exact hh.not_ge (probe_majorizes hb hr hz)

omit [IsFiniteMeasure ν] in
theorem Optimum.upper [IsProbabilityMeasure ν] (h : Optimum K ν e)
    (hb : BoundedMass μ) (hμ : LowerEnergy μ c) :
    ∀ᵐ z ∂μ.restrict K, potential ν z ≤ e :=
  (h.ae_limit hb hμ).mono (fun _ hx => hx.le h.bounded (h.regular _))

omit [IsFiniteMeasure ν] in
theorem Optimum.flat [IsProbabilityMeasure ν] (h : Optimum K ν e) :
    ∀ᵐ z ∂ν, potential ν z = e := by
  filter_upwards [h.ae_self,live_ae ν] with z hz hw
  exact le_antisymm (hz.le h.bounded (h.regular _)) (h.regular_live hw).2

end Disc

end Directions.Mantle
