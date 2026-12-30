module

public import Lift30.Local.LocalRankDecode

/-! # Weak rank limits are unchanged by permutations of bounded displacement -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift.Spatial
open Directions.LatticeGap Average

theorem relabel_sum {g : ℤ → ℝ} {M : ℝ} (hg : ∀ i, |g i| ≤ M)
    (e : ℤ ≃ ℤ) {C : ℤ} (he : ∀ i, |e i-i| ≤ C) (n : ℕ) :
    |(∑ i ∈ ranks n, g i) - ∑ i ∈ ranks n, g (e i)| ≤
      2*C.natAbs*M + 2*C.natAbs*M := by
  let A := ranks (n+C.natAbs)
  have h (s : Finset ℤ) (hsub : s ⊆ A) (hc : s.card = (ranks n).card) :
      |(∑ i ∈ A, g i) - ∑ i ∈ s, g i| ≤ 2*C.natAbs*M := by
    have hd : (A \ s).card = 2*C.natAbs := by
      rw [card_sdiff_of_subset hsub,hc,ranks_card]
      rw [ranks_card]
      omega
    rw [← sum_sdiff (f:=g) hsub,add_sub_cancel_right]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hg i).trans ?_)
    rw [sum_const,nsmul_eq_mul,hd,Nat.cast_mul,Nat.cast_ofNat]
  rw [← sum_image (f:=g) e.injective.injOn]
  refine (abs_sub_le _ (∑ i ∈ A, g i) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    refine h _ ?_ rfl
    intro i hi
    rw [ranks,mem_Icc] at hi
    rw [show A = ranks _ by rfl,ranks,mem_Icc]
    omega
  refine h _ ?_ (card_image_of_injective _ e.injective)
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have hx := abs_le.mp (he i)
  rw [ranks,mem_Icc] at hi
  rw [show A = ranks _ by rfl,ranks,mem_Icc]
  omega

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
  [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

theorem rank_map_relabel {u : ℤ → X} {w : ℤ → Y} {η : ProbabilityMeasure X}
    (ht : Tendsto (rankLaw u) atTop (𝓝 η)) {f : X → Y} (hf : Continuous f)
    (e : ℤ ≃ ℤ) {C : ℤ} (he : ∀ i, |e i-i| ≤ C) (hw : ∀ i, w (e i) = f (u i)) :
    Tendsto (rankLaw w) atTop (𝓝 (η.map f)) := by
  have htw : Tendsto (rankLaw (w ∘ e)) atTop (𝓝 (η.map f)) := by
    rw [show w ∘ e = f ∘ u from funext hw]
    simpa only [rank_map _ hf.measurable] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ η ht hf
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htw g
  let D : ℝ := 2*C.natAbs*‖g‖ + 2*C.natAbs*‖g‖
  have hc : Tendsto (fun n => ((ranks n).card : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    rw [ranks_card,id]
    omega
  have hz : Tendsto (fun n => D / (ranks n).card) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hc
  have hb (n : ℕ) :
      |(∫ x, g x ∂(rankLaw w n : Measure Y)) -
        (∫ x, g x ∂(rankLaw (w ∘ e) n : Measure Y))| ≤ D / (ranks n).card := by
    have hn : (ranks n).Nonempty := card_pos.mp (by simp)
    change |(∫ x, g x ∂(sample (ranks n) hn w : Measure Y)) -
      (∫ x, g x ∂(sample (ranks n) hn (w ∘ e) : Measure Y))| ≤ _
    rw [integral_sample,integral_sample,← mul_sub,abs_mul,abs_of_nonneg (by positivity),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (relabel_sum (g:=fun i => g (w i)) (fun i => (Real.norm_eq_abs _).symm.le.trans
        (g.norm_coe_le_norm _)) e he n) (by positivity)
  have h₀ := h.sub hz
  have h₁ := h.add hz
  rw [sub_zero] at h₀
  rw [add_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₀ h₁ ?_ ?_
  · intro n
    exact sub_le_comm.mp (abs_sub_le_iff.mp (hb n)).2
  intro n
  exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hb n)).1

end Directions.BandGap.Lift.Spatial
