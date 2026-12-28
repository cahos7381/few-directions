module

public import Directions.Reduction.FeketeSupport

/-!
# Removing a small fraction of rows and columns
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Fekete

open scoped Classical Topology Matrix
open Frost MaxVol Plex Filter MeasureTheory
variable {v x y z : ℂ} {w : ℂ → ℂ} {P A S : Finset ℂ} {l n : ℕ}

variable {ι : Type*} {L : Filter ι} {Q R I J : ι → Finset ℂ}
  {μ ν : Measure ℂ} {C α B : ℝ} {u : ι → ℂ} {a : ι → ℂ → ℂ}
  {f g : ι → ℂ → ℝ} {F G : ℂ → ℝ}


open BandGap

def clip (t : ℝ) := min 1 (max 0 t)

theorem clip_continuous : Continuous clip := by unfold clip;fun_prop

theorem clip_unit (t : ℝ) : 0≤clip t ∧ clip t≤1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem clip_left {t : ℝ} (ht : t≤0) : clip t=0 :=
  by rw [clip,max_eq_left ht,min_eq_right zero_le_one]

theorem clip_right {t : ℝ} (ht : 1≤t) : clip t=1 :=
  min_eq_left (ht.trans (le_max_right ..))

theorem count_cut (h : Cloud L Q I μ C α B) (hf : Continuous F) (hn : ∀ x,0≤F x)
    {ε : ℝ} (he : (∫ x, F x ∂μ)<ε) (p : ℂ → Prop) [DecidablePred p]
    (hp : ∀ x, p x → 1≤F x) :
    ∀ᶠ i in L, ((I i).filter p).card < ε*((Q i).card:ℝ) := by
  filter_upwards [h.card_pos,(h.weak _ hf).eventually (gt_mem_nhds he)] with i hi hw
  have hc : (0:ℝ)<(Q i).card := by exact_mod_cast hi
  apply lt_of_le_of_lt _ ((div_lt_iff₀ hc).mp hw)
  rw [← sum_boole]
  refine sum_le_sum fun x _ => ?_
  split
  · exact hp x ‹_›
  · exact hn x

variable {c δ ε : ℝ}

theorem cut_rows (h : Cloud L Q I μ C α B) (hf : Continuous F)
    (hr : ∀ x∈live μ, F x≤c) (hd : 0<δ) (he : 0<ε) :
    ∀ᶠ i in L, ((I i).filter fun x => c+δ≤F x).card < ε*((Q i).card:ℝ) := by
  let g := fun x => clip ((F x-c)/δ)
  have hg : Continuous g := clip_continuous.comp (by fun_prop : Continuous fun x => (F x-c)/δ)
  refine count_cut h hg (fun _ => (clip_unit _).1) ?_ _ ?_
  swap
  · intro x hx
    exact (clip_right ((one_le_div hd).mpr (by linarith))).ge
  · have hz : g =ᵐ[μ] fun _ => 0 := by
      filter_upwards [live_ae μ] with x hx
      exact clip_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hr x hx)) hd.le)
    rwa [integral_congr_ae hz,integral_zero]

variable [IsFiniteMeasure ν]

theorem cut_columns (k : Cloud L Q J ν C α B) (hf : Continuous F)
    (hk : ∀ᵐ x ∂ν, c<F x) (he : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ i in L,
      ((J i).filter fun x => F x≤c+2*δ).card < ε*((Q i).card:ℝ) := by
  let d := fun j : ℕ => (1:ℝ)/(j+1:ℝ)
  have hd (j) : 0<d j := by unfold d;positivity
  let g := fun j x => clip ((c+3*d j-F x)/d j)
  have hg (j) : Continuous (g j) := clip_continuous.comp
    (by fun_prop : Continuous fun x => (c+3*d j-F x)/d j)
  have hu : Tendsto (fun j => ∫ x, g j x ∂ν) atTop (𝓝 (∫ _x:ℂ, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun j => (hg j).aestronglyMeasurable) (integrable_const _) (fun j => ?_) ?_
    · exact Eventually.of_forall fun x => by
        unfold g
        rw [Real.norm_eq_abs,abs_of_nonneg (clip_unit _).1]
        exact (clip_unit _).2
    · filter_upwards [hk] with x hx
      have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      apply tendsto_const_nhds.congr'
      filter_upwards [ht.eventually (gt_mem_nhds (show 0<(F x-c)/3 by linarith))] with j hj
      exact (clip_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (hd j).le)).symm
  rw [integral_zero] at hu
  obtain ⟨j,hj⟩ := (hu.eventually (gt_mem_nhds he)).exists
  refine ⟨d j,hd j,count_cut k (hg j) (fun _ => (clip_unit _).1) hj _ ?_⟩
  intro x hx
  exact (clip_right ((one_le_div (hd j)).mpr (by linarith))).ge

end Fekete

end Directions
