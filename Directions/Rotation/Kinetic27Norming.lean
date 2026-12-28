module

public import Directions.Rotation.Kinetic27Endpoint

/-!
# Countable norming families for horizontal half-plane probes
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {ρ : Measure Plane} [IsFiniteMeasure ρ] {σ : Measure ℝ} {s t a : ℝ}
    {b : ℝ → ℝ}

theorem probe_cont (hv : ∀ x : ℝ, ρ (Prod.fst ⁻¹' {x}) = 0) (s c : ℝ) :
    Continuous (probe ρ s c) := by
  let ν := (ρ.restrict (below s c)).map Prod.fst
  have : NullSingletonClass ν := by
    constructor
    intro x
    rw [show ν = _ from rfl,Measure.map_apply measurable_fst (measurableSet_singleton x),
      Measure.restrict_apply (measurable_fst (measurableSet_singleton x))]
    exact measure_mono_null inter_subset_left (hv x)
  have hw : probe ρ s c = fun q => level ρ s c - 2 * lineCDF ν q := by
    funext q
    simp only [probe,lineCDF,ν,map_measureReal_apply measurable_fst measurableSet_Iic,
      measureReal_restrict_apply (measurable_fst measurableSet_Iic),weight]
    rw [inter_comm]
  rw [hw]
  exact continuous_const.sub (continuous_const.mul (lineCDF_cont _))

theorem weight_change (ρ : Measure Plane) [IsFiniteMeasure ρ] (s b t c : ℝ)
    {X : Set ℝ} (hx : MeasurableSet X) :
    weight ρ t c X - weight ρ s b X =
      ρ.real ((below t c \ below s b) ∩ (Prod.fst ⁻¹' X)) -
      ρ.real ((below s b \ below t c) ∩ (Prod.fst ⁻¹' X)) := by
  rw [weight,weight,weigh_change ρ ((below_meas _ _).inter (measurable_fst hx))
    ((below_meas _ _).inter (measurable_fst hx)),← inter_sdiff_distrib_right,
    ← inter_sdiff_distrib_right]

theorem turn_eq_probe (ρ : Measure Plane) [IsFiniteMeasure ρ] (hst : s < t) (b c : ℝ) :
    turn ρ s b t c = probe ρ t c ((b-c)/(t-s)) - probe ρ s b ((b-c)/(t-s)) := by
  let X : Set Plane := Prod.fst ⁻¹' Iic ((b-c)/(t-s))
  have h₁ : below s b \ below t c ⊆ X := fun _ hp => (lost_coord hst hp).le
  have h₂ : (below t c \ below s b) ∩ X = ∅ :=
    eq_empty_of_forall_notMem (fun p h => (gained_coord hst h.1).not_ge h.2)
  have he := weight_change ρ s b t c (measurableSet_Iic (a := (b-c)/(t-s)))
  rw [h₂,measureReal_empty,inter_eq_self_of_subset_left h₁] at he
  unfold probe
  rw [turn_split]
  linarith only [he,level_change ρ s b t c]

def samples (ρ : Measure Plane) (b : ℝ → ℝ) (r : ℝ) (i : ℚ) (s : ℝ) :=
  probe ρ s (b s) (i+r)

theorem norming_samples (hv : ∀ x : ℝ, ρ (Prod.fst ⁻¹' {x}) = 0) (b : ℝ → ℝ) (r : ℝ) :
    Norming (samples ρ b r) (fun s t => turn ρ s (b s) t (b t)) := by
  intro s t M hst h
  change turn ρ s (b s) t (b t) ≤ M
  rcases hst.eq_or_lt with he | he
  · subst t
    rw [turn_self]
    exact (abs_nonneg _).trans (h 0)
  have hp (x : ℝ) : |probe ρ t (b t) (x+r) - probe ρ s (b s) (x+r)| ≤ M := by
    apply Rat.denseRange_cast.induction_on (p := fun x : ℝ =>
      |probe ρ t (b t) (x+r) - probe ρ s (b s) (x+r)| ≤ M) x _ h
    exact isClosed_le (((probe_cont hv t (b t)).sub (probe_cont hv s (b s))).abs.comp
      (continuous_id'.add continuous_const)) continuous_const
  rw [turn_eq_probe ρ he]
  have hu := hp ((b s-b t)/(t-s) - r)
  rw [sub_add_cancel] at hu
  exact (le_abs_self _).trans hu

variable [IsFiniteMeasure σ]

theorem rank_turn (ho : ObservationBound ρ σ)
    (hb : Controlled σ a (fun s => level ρ s (b s))) (hst : s ≤ t) :
    turn ρ s (b s) t (b t) ≤ (a+2)*(lineCDF σ t-lineCDF σ s) := by
  have h := hb.bound s t hst
  linarith only [h,turn_bound ho hst (b s) (b t)]

theorem control_samples (ho : ObservationBound ρ σ)
    (hb : Controlled σ a (fun s => level ρ s (b s))) (r : ℝ) (i : ℚ) :
    Controlled σ (a+2) (samples ρ b r i) := by
  refine ⟨by linarith only [hb.nonneg],fun s t hst => ?_⟩
  rw [abs_sub_comm]
  exact (probe_le_turn _ _ _ _ _ _).trans (rank_turn ho hb hst)

theorem control_weight (ho : ObservationBound ρ σ)
    (hb : Controlled σ a (fun s => level ρ s (b s))) {X : Set ℝ} (hx : MeasurableSet X) :
    Controlled σ (a+2) (fun s => weight ρ s (b s) X) := by
  refine ⟨by linarith only [hb.nonneg],fun s t hst => ?_⟩
  rw [abs_sub_comm]
  exact (weight_le_turn _ _ _ _ _ hx).trans (rank_turn ho hb hst)

end Directions.Kinetic
