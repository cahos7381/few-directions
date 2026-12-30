/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankSlope

/-!
# The two comparison sites squeeze the clock average
-/

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

variable {d : Diagram} {x u τ v : ℤ → ℝ} {a δ : ℝ} {p q : ℤ}

theorem avg_close (h : Tendsto (avg u) atTop (𝓝 a)) (he : 0 < δ) :
    ∃ N : ℕ, ∀ i : ℤ, N ≤ i → (a-δ)*i ≤ u i-u 0 ∧ u i-u 0 ≤ (a+δ)*i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp h δ he).and
    (eventually_gt_atTop 0))
  refine ⟨N,?_⟩
  intro i hi
  obtain ⟨hh,hp⟩ := hN i.toNat (by omega)
  have hp' : 0 < (i.toNat:ℝ) := by exact_mod_cast hp
  rw [Real.dist_eq,abs_sub_lt_iff] at hh
  have h₁ := (le_div_iff₀ hp').mp (show a-δ ≤ avg u i.toNat by linarith only [hh.2])
  have h₂ := (div_le_iff₀ hp').mp (show avg u i.toNat ≤ a+δ by linarith only [hh.1])
  rw [← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg (by omega)] at h₁
  rw [← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg (by omega)] at h₂
  exact ⟨h₁,h₂⟩

def lo (a g w δ : ℝ) := ((a-δ)*(g-δ)-δ)/(w+δ)

def hi (a g w δ : ℝ) := ((a+δ)*(g+δ)+δ)/(w-δ)

theorem Track.squeeze (h : Track d x u τ v) (hu : Tendsto (avg u) atTop (𝓝 a))
    (he : 0 < δ) (ha : δ < a) (hd : δ < v p-v q) (hw : δ < x q-x p) :
    ∀ᶠ n : ℕ in atTop,
      lo a (v p-v q) (x q-x p) δ ≤ avg τ n ∧ avg τ n ≤ hi a (v p-v q) (x q-x p) δ := by
  obtain ⟨N,hN⟩ := avg_close hu he
  filter_upwards [h.bracket p q he hd,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((N:ℝ)/(v p-v q-δ))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (|u p-u 0|/δ))]
    with n hn hn' h₁ h₂
  obtain ⟨i,k,hil,hir,hkl,hkr,hi',hk'⟩ := hn
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hN' : (N:ℝ) ≤ i := by
    linarith only [(div_le_iff₀ (sub_pos.mpr hd)).mp h₁,hil]
  have hN'' : (N:ℝ) ≤ k := hN'.trans (hir.trans hkl).le
  have h₃ := (hN i (by exact_mod_cast hN')).1
  have h₄ := (hN k (by exact_mod_cast hN'')).2
  have h₅ := abs_le.mp ((div_le_iff₀ he).mp h₂)
  have h₆ := mul_le_mul_of_nonneg_left hil.le (sub_nonneg.mpr ha.le)
  have h₇ := mul_le_mul_of_nonneg_left hkr.le (add_pos (he.trans ha) he).le
  unfold avg lo hi
  rw [h.origin,sub_zero]
  constructor
  · apply (div_le_div_iff₀ (show 0 < x q-x p+δ by linarith only [he,hw]) hn₀).mpr
    linarith only [h₃,h₅.2,h₆,hi']
  apply (div_le_div_iff₀ hn₀ (sub_pos.mpr hw)).mpr
  linarith only [h₄,h₅.1,h₇,hk']

end Directions.BandGap.Lift.Rank
