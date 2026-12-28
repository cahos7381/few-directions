module

public import Directions.Reduction.FrostCounts

/-!
# Transferring fixed-radius disk estimates to a weak limit of subsets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Frost

open MeasureTheory Filter
open scoped Classical Topology
variable {X : Type*} {C α r t : ℝ}

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {B : ℝ}
  {ι : Type*} {L : Filter ι} {P A : ι → Finset ℂ}

/-- Mass one over the size of the *ambient* sample, even for a subset. -/
structure Cloud (L : Filter ι) (P A : ι → Finset ℂ) (μ : Measure ℂ) (C α B : ℝ) : Prop where
  pos : 0<C
  exponent : 0<α
  size : Tendsto (fun i => (P i).card) L atTop
  sub : ∀ᶠ i in L, A i ⊆ P i
  count : Counts L P C α
  bound : ∀ᶠ i in L, ∀ x∈P i, ‖x‖ ≤ B
  compact : ∀ᵐ x ∂μ, ‖x‖ ≤ B
  weak : ∀ f : ℂ → ℝ, Continuous f →
    Tendsto (fun i => average (P i).card (A i) f) L (𝓝 (∫ x, f x ∂μ))

omit [IsFiniteMeasure μ] in
/-- Original, stronger input with a simultaneous power estimate at every radius. -/
theorem Cloud.of_disk (hc : 0<C) (hα : 0<α)
    (hs : Tendsto (fun i => (P i).card) L atTop)
    (hsub : ∀ᶠ i in L, A i ⊆ P i)
    (hd : ∀ᶠ i in L, DiskCount (P i) C α)
    (hb : ∀ᶠ i in L, ∀ x∈P i, ‖x‖ ≤ B)
    (hk : ∀ᵐ x ∂μ, ‖x‖ ≤ B)
    (hw : ∀ f : ℂ → ℝ, Continuous f →
      Tendsto (fun i => average (P i).card (A i) f) L (𝓝 (∫ x, f x ∂μ))) :
    Cloud L P A μ C α B :=
  ⟨hc,hα,hs,hsub,Counts.of_disk hc hα hd,hb,hk,hw⟩

theorem continuous_integrable {f : ℂ → ℝ} (hb : ∀ᵐ x ∂μ, ‖x‖≤B) (hf : Continuous f) :
    Integrable f μ := by
  have hh : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0:ℂ) B := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hb
  have hi := (hf.continuousOn.integrableOn_compact
    (μ:=μ) (isCompact_closedBall (0:ℂ) B)).integrable
  rwa [Measure.restrict_eq_self_of_ae_mem hh] at hi

omit [IsFiniteMeasure μ] in
theorem Cloud.cast_size (h : Cloud L P A μ C α B) :
    Tendsto (fun i => ((P i).card:ℝ)) L atTop :=
  tendsto_natCast_atTop_atTop.comp h.size

omit [IsFiniteMeasure μ] in
theorem Cloud.card_pos (h : Cloud L P A μ C α B) :
    ∀ᶠ i in L, 0<((P i).card:ℝ) :=
  h.cast_size.eventually (eventually_gt_atTop 0)

def tent (t : ℝ) (z x : ℂ) : ℝ := min 1 (max 0 ((2*t-‖x-z‖)/t))

theorem tent_continuous (t : ℝ) (z : ℂ) : Continuous (tent t z) := by
  unfold tent
  fun_prop

theorem tent_lower (h : Cloud L P A μ C α B) (ht : 0<t) (z : ℂ) :
    μ.real {x | ‖x-z‖<t} ≤ ∫ x, tent t z x ∂μ := by
  have hs : MeasurableSet {x | ‖x-z‖<t} :=
    measurableSet_lt (by fun_prop) measurable_const
  have he := integral_indicator_const (μ:=μ) (1:ℝ) hs
  rw [smul_eq_mul,mul_one] at he
  rw [← he]
  refine integral_mono ((integrable_const _).indicator hs)
    (continuous_integrable h.compact (tent_continuous t z)) ?_
  intro x
  by_cases hx : x∈{x : ℂ | ‖x-z‖<t}
  · rw [Set.indicator_of_mem hx]
    change ‖x-z‖<t at hx
    exact le_min le_rfl (le_max_of_le_right ((le_div_iff₀ ht).mpr (by linarith)))
  rw [Set.indicator_of_notMem hx]
  exact le_min zero_le_one (le_max_left ..)

theorem tent_at {P A : Finset ℂ} (ha : A⊆P)
    (ht : 0<t) (z : ℂ) (hn : 0<(P.card:ℝ))
    (h : ((P.filter fun x => ‖x-z‖ ≤ 2*t).card:ℝ) ≤ max 1 (C * (P.card:ℝ) * (2*t)^α)) :
    average P.card A (tent t z) ≤ max (1/(P.card:ℝ)) (C*(2*t)^α) := by
  have h₁ : (∑ x ∈ A, tent t z x) ≤ ((A.filter fun x => ‖x-z‖≤2*t).card:ℝ) := by
    rw [←sum_boole]
    apply sum_le_sum
    intro x _
    split
    · exact min_le_left ..
    next hh =>
      have h₀ : (2*t-‖x-z‖)/t ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le
      rw [tent,max_eq_left h₀]
      exact min_le_right ..
  have h₂ := (Nat.cast_le (α:=ℝ)).mpr (card_le_card (filter_subset_filter
    (fun x => ‖x-z‖ ≤ 2*t) ha))
  unfold average
  rw [div_le_iff₀ hn,max_mul_of_nonneg _ _ hn.le,div_mul_cancel₀ _ hn.ne']
  exact h₁.trans (h₂.trans (h.trans_eq (by ring_nf)))

theorem tent_upper {P A : Finset ℂ} (h : DiskCount P C α) (ha : A⊆P)
    (ht : 0<t) (z : ℂ) (hn : 0<(P.card:ℝ)) :
    average P.card A (tent t z) ≤ max (1/(P.card:ℝ)) (C*(2*t)^α) :=
  tent_at ha ht z hn (h z _ (by positivity))

variable [L.NeBot]

theorem Cloud.limit_disk (h : Cloud L P A μ C α B) (ht : 0<t) (z : ℂ) :
    μ.real {x | ‖x-z‖<t} ≤ C*(2*t)^α := by
  have hg := (h.cast_size.const_div_atTop 1).max (tendsto_const_nhds (x:=C*(2*t)^α))
  have hC := h.pos
  rw [max_eq_right (by positivity : 0≤C*(2*t)^α)] at hg
  apply (tent_lower h ht z).trans
  refine le_of_tendsto_of_tendsto (h.weak _ (tent_continuous t z)) hg ?_
  filter_upwards [h.count.fixed z (2*t) (by positivity),h.sub,h.card_pos] with i hi ha hn
  exact tent_at ha ht z hn hi

theorem Cloud.small_balls (h : Cloud L P A μ C α B) {z : ℂ} {D : ℝ} {d : ℂ → ℝ}
    (hD : 0<D) (hd : ∀ x, ‖x-z‖ ≤ D*d x) : SmallBalls μ d (C*(2*D)^α) α := by
  intro t ht
  have hm : {x | d x < t} ⊆ {x | ‖x-z‖ < D*t} :=
    fun x hx => (hd x).trans_lt (mul_lt_mul_of_pos_left hx hD)
  refine (measureReal_mono hm).trans ((h.limit_disk (mul_pos hD ht) z).trans_eq ?_)
  rw [←mul_assoc,Real.mul_rpow (by positivity : 0≤2*D) ht.le,mul_assoc]

theorem power_zero (C : ℝ) (ha : 0<α) :
    Tendsto (fun r : ℝ => C*r^α) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := hi.rpow_const (Or.inr ha.le)
  simpa only [id_eq,Real.zero_rpow ha.ne',mul_zero] using ht.const_mul C

theorem null_singleton {d : ℂ → ℝ} (h : SmallBalls μ d C α) (ha : 0<α) :
    ∀ᵐ x ∂μ, 0<d x := by
  have he : μ.real {x | ¬0<d x} ≤ 0 := by
    apply ge_of_tendsto (power_zero C ha)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (measureReal_mono (show {x | ¬0<d x} ⊆ {x | d x < t} from
      fun _ hx => lt_of_le_of_lt (le_of_not_gt hx) ht)).trans (h t ht)
  rw [ae_iff]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm he measureReal_nonneg)

end Frost

end Directions
