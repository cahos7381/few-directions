/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LabelFrequent
public import Lift30.Ranks.ScorePaths

/-!
# Measurable heavy labels and the two recurrence estimates

Only the lower endpoint of each swap is counted. This avoids assigning
a second, potentially different, threshold to the same meeting.
-/

@[expose] public section
noncomputable section

open Finset Filter MeasureTheory
open scoped Classical
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths

namespace Lift30.Second

def level (k : ℕ) : ℝ := 1/((k:ℝ)+1)

theorem level_pos (k : ℕ) : 0 < level k := by unfold level;positivity

theorem level_anti : Antitone level :=
  fun _ _ h => one_div_le_one_div_of_le (by positivity) (by gcongr)

variable {K : Type*} [TopologicalSpace K] {R : Readout K} {w : World K}
  {j t a : ℤ} {k l m : ℕ}

def bright (R : Readout K) (k : ℕ) (w : World K) :=
  (flow K).Site w ∧ level k ≤ |R.velocity w 0-R.velocity w 1|

def lights (R : Readout K) (k : ℕ) (t a : ℤ) : Set (World K) :=
  {w | bright R k (shift (t,a) w)}

def heavy (R : Readout K) (k : ℕ) (w : World K) (t : ℤ) :=
  ∀ m ≥ k+1, m ≤ (k+1)*(badSet (lights R k t) w m).card

def labels (R : Readout K) (k : ℕ) (t : ℤ) := {w | heavy R k w t}

structure Generous (R : Readout K) (w : World K) : Prop where
  spatial : ∀ k t, Frequent (lights R k t) w
  temporal : ∀ k, Frequent (labels R k) w
  sparse : Thin (late (heavy R)) w

theorem lights_mono (h : k ≤ l) : lights R k t a ⊆ lights R l t a :=
  fun _ hh => ⟨hh.1,(level_anti h).trans hh.2⟩

theorem heavy_mono (h : k ≤ l) (hw : heavy R k w t) : heavy R l w t := by
  intro m hm
  apply (hw m (by omega)).trans
  apply Nat.mul_le_mul (by omega)
  apply card_le_card
  intro a ha
  have ⟨hm,he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hm,lights_mono h he⟩

theorem heavy_shift : heavy R k w (j+t) ↔ heavy R k (shift (j,0) w) t := by
  have he (a : ℤ) : lights R k (j+t) a = shift (j,0) ⁻¹' lights R k t a := by
    ext w
    simp [lights,shift_shift,add_comm t j]
  simp only [heavy,badSet,he,Set.mem_preimage]

theorem Generous.thick (h : Generous R w) (ha : w ∈ lights R k t a) :
    ∃ l, heavy R l w t := by
  obtain ⟨D,_,hd⟩ := h.spatial k t ⟨a,ha⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hd
  let l := max k (max D M)
  have hk : k ≤ l := by unfold l;omega
  have hl : D ≤ l := by unfold l;omega
  refine ⟨l,?_⟩
  intro m hm
  apply (hM m (by unfold l at hm;omega) 0 (by simp only [Tail.axis,mem_Icc];omega)).trans
  apply Nat.mul_le_mul (by omega)
  apply card_le_card
  intro b hb
  obtain ⟨hb,he⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨by simp only [interval,Tail.axis,mem_Icc] at hb ⊢;omega,
    lights_mono hk he⟩

section Stationarity

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  {μ : Measure (World K)}

theorem lights_stationary (h : (flow K).Stationary μ) (R : Readout K) (k : ℕ) (t : ℤ) :
    Stationary μ (lights R k t) := by
  constructor
  · intro a
    have he : MeasurableSet {w | bright R k w} :=
      h.measurable_site.inter (measurableSet_le measurable_const
        (((R.vel_cont 0).sub (R.vel_cont 1)).abs.measurable))
    have hf := (h.root t a).measurable he
    simpa only [lights,Set.preimage,Set.mem_ofPred_eq,root_eq] using hf
  intro i
  refine ⟨shift (0,i),h.space i,Eventually.of_forall ?_⟩
  intro w a
  simp [lights,shift_shift,add_comm a i]

theorem labels_measurable (h : (flow K).Stationary μ) (R : Readout K) (k : ℕ) (t : ℤ) :
    MeasurableSet (labels R k t) := by
  unfold labels heavy
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro m
  apply (MeasurableSet.const _).imp
  apply measurableSet_le measurable_const (measurable_const.mul _)
  simp only [badSet,card_filter]
  exact Finset.measurable_sum _ fun a _ => Measurable.ite
    ((lights_stationary h R k t).sets a) measurable_const measurable_const

theorem labels_stationary (h : (flow K).Stationary μ) (R : Readout K) (k : ℕ) :
    Stationary μ (labels R k) := by
  refine ⟨labels_measurable h R k,fun j => ⟨shift (j,0),h.time j,?_⟩⟩
  exact Eventually.of_forall fun _ _ => heavy_shift

theorem generous [IsFiniteMeasure μ] (h : (flow K).Stationary μ) (R : Readout K) :
    ∀ᵐ w ∂μ, Generous R w := by
  have hs := ae_all_iff.mpr fun k => ae_all_iff.mpr fun t =>
    frequent (lights_stationary h R k t)
  have ht := ae_all_iff.mpr fun k => frequent (labels_stationary h R k)
  have hl : ∀ᵐ w ∂μ, Thin (late (heavy R)) w := by
    refine thin_delay (fun k i => labels_measurable h R k i)
      (fun _ _ hkl _ _ => heavy_mono hkl) ?_
    exact fun j => ⟨shift (j,0),h.time j,Eventually.of_forall fun _ _ _ => heavy_shift⟩
  filter_upwards [hs,ht,hl] with w hw hw' hw''
  exact ⟨hw,hw',hw''⟩

end Stationarity
end Lift30.Second
