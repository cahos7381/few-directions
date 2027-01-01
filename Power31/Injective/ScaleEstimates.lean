/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WildScale

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.LatticeGap
open Topology

theorem UnitGrowth.uniform {f : ℤ → ℝ} (h : UnitGrowth f)
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℤ, |(i:ℝ)| ≤ C*n ∨ |f i| ≤ C*n →
      |f i-(i:ℝ)| ≤ ε*n := by
  obtain ⟨b,_,hb⟩ := h.bounds
  let K := 2*|C|+1
  have hK : 0 < K := by unfold K; positivity
  let δ := ε/K
  have hδ : 0 < δ := div_pos hε hK
  have he : ∀ᶠ i : ℤ in cofinite, |f i-(i:ℝ)| ≤ δ*|(i:ℝ)| := by
    filter_upwards [Metric.tendsto_nhds.mp h δ hδ, eventually_cofinite_ne 0] with i hi hn
    have hi' : |f i/(i:ℝ)-1| < δ := by rwa [Real.dist_eq] at hi
    have ht := mul_le_mul_of_nonneg_right hi'.le (abs_nonneg (i:ℝ))
    rwa [←abs_mul,sub_mul,div_mul_cancel₀ _ (by exact_mod_cast hn : (i:ℝ) ≠ 0),one_mul] at ht
  obtain ⟨M,hM⟩ := ((eventually_cofinite.mp he).image (fun i => |f i-(i:ℝ)|)).bddAbove
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop b),
    (hn.const_mul_atTop hε).eventually (eventually_ge_atTop M)] with n hbn hMn i hi
  by_cases ht : |f i-(i:ℝ)| ≤ δ*|(i:ℝ)|
  · have hu : |(i:ℝ)| ≤ K*n := by
      have hp := mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg (α:=ℝ) n)
      dsimp only [K]
      rcases hi with hi|hi
      · linarith [abs_nonneg (i:ℝ),Nat.cast_nonneg (α:=ℝ) n]
      linarith [hb i]
    apply ht.trans
    have hm := mul_le_mul_of_nonneg_left hu hδ.le
    rwa [←mul_assoc,show δ*K = ε from div_mul_cancel₀ _ hK.ne'] at hm
  exact le_trans (hM ⟨i,ht,rfl⟩) hMn

end Directions.LatticeGap

namespace Directions.BandGap.Lift.Rank

theorem Fills.around {P : ℤ → Prop} (h : Fills P) (h' : Fills (fun i => P (-i)))
    (z : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ i, P i ∧ |(i:ℝ)-z*n| ≤ δ*n := by
  rcases lt_trichotomy 0 z with hz|hz|hz
  · filter_upwards [h z (z+δ) hz (by linarith)] with n hn
    obtain ⟨i,hi,hj,hk⟩ := hn
    exact ⟨i,hk,abs_le.mpr ⟨by nlinarith [Nat.cast_nonneg (α:=ℝ) n],by linarith⟩⟩
  · subst z
    filter_upwards [h (δ/2) δ (by linarith) (by linarith)] with n hn
    obtain ⟨i,hi,hj,hk⟩ := hn
    exact ⟨i,hk,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  filter_upwards [h' (-z) (-z+δ) (by linarith) (by linarith)] with n hn
  obtain ⟨i,hi,hj,hk⟩ := hn
  refine ⟨-i,hk,?_⟩
  rw [Int.cast_neg]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Fills.uniform {P : ℤ → Prop} (h : Fills P) (h' : Fills (fun i => P (-i)))
    (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, |z| ≤ C*n → ∃ i, P i ∧ |(i:ℝ)-z| ≤ δ*n := by
  obtain ⟨s,_,hs⟩ := (isCompact_Icc (a:=-C) (b:=C)).elim_nhds_subcover
    (fun z => Metric.ball z (δ/2)) (fun _ _ => Metric.ball_mem_nhds _ (half_pos hδ))
  filter_upwards [(eventually_all_finset s).mpr
    (fun z _ => h.around h' z (half_pos hδ)),eventually_gt_atTop 0] with n hn h₀ z hz
  have hp : 0 < (n:ℝ) := by exact_mod_cast h₀
  have hz' : z/n ∈ Set.Icc (-C) C := by
    rw [Set.mem_Icc,←abs_le,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hz
  obtain ⟨y,hy,hy'⟩ := Set.mem_iUnion₂.mp (hs hz')
  obtain ⟨i,hi,hj⟩ := hn y hy
  have ht := mul_le_mul_of_nonneg_right (Metric.mem_ball.mp hy').le hp.le
  rw [Real.dist_eq,←abs_of_pos hp] at ht
  rw [abs_of_pos hp] at ht
  have hu : |z-y*n| ≤ δ/2*n := by
    rwa [show z-y*n = (z/n-y)*n by rw [sub_mul,div_mul_cancel₀ _ hp.ne'],abs_mul,
      abs_of_pos hp]
  refine ⟨i,hi,?_⟩
  linarith only [hj,hu,abs_sub_le (i:ℝ) (y*n) z,abs_sub_comm (y*n) z]

end Directions.BandGap.Lift.Rank
