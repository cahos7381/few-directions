module

public import Directions.Rigidity.Mantle27Perturb

/-!
# A strict perturbation preserving small gradients on arbitrary marked subsets
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Wolff


open Complex Metric
variable {u f g : ℂ → ℝ} {z v w : ℂ} {a b c d h δ r t R M C x y : ℝ}

theorem perturb_close (hu : ContDiff ℝ 2 u) (hδ : 0 < δ) (R : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ Q R,
      |dx (perturb u t) z - dx u z| < δ ∧ |dy (perturb u t) z - dy u z| < δ := by
  have ht : Tendsto (fun t : ℝ => (2*t)*R) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      (show ContinuousAt (fun t : ℝ => (2*t)*R) 0 by fun_prop)
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const hδ] with t hp hb
  intro z hz
  change 0 < t at hp
  simp only [perturb_dx hu,perturb_dy hu,add_sub_cancel_left,abs_mul,abs_of_pos hp,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact ⟨(mul_le_mul_of_nonneg_left hz.1 (by positivity)).trans_lt hb,
    (mul_le_mul_of_nonneg_left hz.2 (by positivity)).trans_lt hb⟩

theorem perturb_controls (hu : ContDiff ℝ 2 u) (hδ : 0 < δ)
    (hl : ∀ z ∈ Q R, 0 ≤ lap u z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ Q R,
      |dx (perturb u t) z| < |dx u z| + δ ∧ |dy (perturb u t) z| < |dy u z| + δ ∧
      0 < lap (perturb u t) z ∧ lap u z ≤ lap (perturb u t) z := by
  filter_upwards [self_mem_nhdsWithin,perturb_close hu hδ R] with t hp hb
  intro z hz
  change 0 < t at hp
  obtain ⟨hx,hy⟩ := hb z hz
  have hl' := hl z hz
  have he := perturb_lap hu t z
  refine ⟨?_,?_,by linarith only [hp,hl',he],by linarith only [hp,he]⟩
  · linarith only [hx,abs_sub_abs_le_abs_sub (dx (perturb u t) z) (dx u z)]
  linarith only [hy,abs_sub_abs_le_abs_sub (dy (perturb u t) z) (dy u z)]

theorem perturb_choice (hu : ContDiff ℝ 2 u) (hδ : 0 < δ)
    (hx : ∀ z ∈ Q R, |dx u z| ≤ M) (hy : ∀ z ∈ Q R, |dy u z| ≤ M)
    (hl : ∀ z ∈ Q R, 0 ≤ lap u z) :
    ∃ f : ℂ → ℝ, ContDiff ℝ 2 f ∧ (∀ z ∈ Q R, 0 < lap f z) ∧
      (∀ z ∈ Q R, |dx f z| ≤ M+1) ∧ (∀ z ∈ Q R, |dy f z| ≤ M+1) ∧
      (∀ z ∈ Q R, lap u z ≤ lap f z) ∧
      ∀ z ∈ Q R, |dx u z| ≤ δ → |dy u z| ≤ δ → |dx f z| < 2*δ ∧ |dy f z| < 2*δ := by
  obtain ⟨t,ht⟩ := (perturb_controls hu (lt_min hδ one_pos) hl).exists
  refine ⟨perturb u t,perturb_smooth hu t,fun z hz => (ht z hz).2.2.1,?_,?_,
    fun z hz => (ht z hz).2.2.2,?_⟩
  · exact fun z hz => (ht z hz).1.le.trans (add_le_add (hx z hz) (min_le_right ..))
  · exact fun z hz => (ht z hz).2.1.le.trans (add_le_add (hy z hz) (min_le_right ..))
  intro z hz hz₁ hz₂
  rw [two_mul]
  exact ⟨(ht z hz).1.trans_le (add_le_add hz₁ (min_le_left ..)),
    (ht z hz).2.1.trans_le (add_le_add hz₂ (min_le_left ..))⟩

end Directions.Wolff
