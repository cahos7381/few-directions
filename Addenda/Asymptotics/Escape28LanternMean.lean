module

public import Addenda.Asymptotics.Escape28LanternCount
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Space-time averaging of a marked row

Cell events may be arbitrarily dependent. The only uniform integrability
input is tightness of the number of particles divided by window size.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory
open scoped Classical ENNReal

namespace Directions.BandGap.Escape28.Clock.Row

variable {α Ω : Type} [Nonempty α] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R : Ω → Row α} {f : Ω → α → α}
    {K L T q D : ℕ}

def event (R : Ω → Row α) (f : Ω → α → α) (K L : ℕ) (c : ℕ × ℕ) :=
  {w | (R w).Cell (f w) K L c.1 c.2}

theorem mean (ht : 0 < T) (hq : 0 < q) (hn : horizon q K D ≤ T)
    (hr : ∀ᵐ w ∂μ, (R w).CanRead)
    (hm : ∀ c, MeasurableSet (event R f K L c))
    (he : ∀ c, μ.real (event R f K L c) = μ.real (event R f K L (0,0)))
    {W : Set Ω} (hw : MeasurableSet W)
    (hc : ∀ w ∉ W, (R w).Economical D L T) :
    μ.real (event R f K L (0,0)) ≤ 1/(q:ℝ)+μ.real W := by
  let A := range T ×ˢ range T
  let g (c : ℕ × ℕ) : Ω → ℝ := (event R f K L c).indicator 1
  have hi (c) (_ : c ∈ A) : Integrable (g c) μ :=
    (integrable_const (1:ℝ)).indicator (hm c)
  have hs : (∫ w, ∑ c ∈ A, g c w ∂μ) =
      (T:ℝ)^2*μ.real (event R f K L (0,0)) := by
    rw [integral_finsetSum A hi]
    apply Eq.trans (sum_congr rfl (fun c _ => (integral_indicator_one (μ:=μ) (hm c)).trans (he c)))
    rw [sum_const,nsmul_eq_mul]
    simp [A,sq]
  let F : Ω → ℝ := W.indicator (fun _ => (T:ℝ)^2)
  have hF : Integrable F μ := (integrable_const _).indicator hw
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hh : ∀ᵐ w ∂μ, ∑ c ∈ A, g c w ≤ (T:ℝ)^2/q+F w := by
    filter_upwards [hr] with w h
    have ha : (∑ c ∈ A, g c w) = ((R w).lit (f w) K L T).card := by
      unfold lit
      rw [card_filter]
      simp [g,A,event,Set.indicator]
    rw [ha]
    by_cases hW : w ∈ W
    · rw [show F w=(T:ℝ)^2 from Set.indicator_of_mem hW _]
      have hu : ((R w).lit (f w) K L T).card ≤ T^2 := by
        unfold lit
        exact (card_filter_le ..).trans_eq (by rw [card_product,card_range,sq])
      apply le_add_of_nonneg_of_le (by positivity)
      exact_mod_cast hu
    rw [show F w=0 from Set.indicator_of_notMem hW _, add_zero]
    apply (le_div_iff₀ hq').mpr
    rw [mul_comm]
    exact_mod_cast (cells_sparse hq hn h (hc w hW) (f w)).le
  have hh' := integral_mono_ae (integrable_finsetSum A hi) ((integrable_const _).add hF) hh
  rw [hs,integral_add' (integrable_const _) hF,integral_const,probReal_univ,one_smul] at hh'
  change (T:ℝ)^2*μ.real (event R f K L (0,0)) ≤ (T:ℝ)^2/q + ∫ w, F w ∂μ at hh'
  unfold F at hh'
  rw [integral_indicator_const _ hw,smul_eq_mul] at hh'
  apply le_of_mul_le_mul_left _ (show 0 < (T:ℝ)^2 by positivity)
  exact hh'.trans_eq (by ring)

def Tight (μ : Measure Ω) (R : Ω → Row α) : Prop :=
  ∀ L : ℕ, ∀ ε : ℝ, 0 < ε → ∃ D N : ℕ, ∀ T ≥ N, ∃ W : Set Ω,
    MeasurableSet W ∧ μ.real W ≤ ε ∧ ∀ w ∉ W, (R w).Economical D L T

theorem zero_event (hr : ∀ᵐ w ∂μ, (R w).CanRead) (hd : Tight μ R)
    (hm : ∀ c, MeasurableSet (event R f K L c))
    (he : ∀ c, μ.real (event R f K L c) = μ.real (event R f K L (0,0))) :
    μ (event R f K L (0,0)) = 0 := by
  apply (measureReal_eq_zero_iff (by finiteness)).mp
  by_contra h
  let p := μ.real (event R f K L (0,0))
  have hp : 0 < p/2 := half_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm h))
  obtain ⟨q,hq⟩ := exists_nat_one_div_lt hp
  obtain ⟨D,N,hu⟩ := hd L _ hp
  let T := N+horizon (q+1) K D+1
  obtain ⟨W,hw,hv,hc⟩ := hu T (by unfold T; omega)
  have h' := mean (K:=K) (q:=q+1) (by unfold T; omega) (by omega)
    (by unfold T; omega) hr hm he hw hc
  change p ≤ 1/((q+1:ℕ):ℝ)+μ.real W at h'
  push_cast at h'
  linarith only [h',hq,hv]

end Directions.BandGap.Escape28.Clock.Row
