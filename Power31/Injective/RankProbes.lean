/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.RankAnchor

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}

namespace Anchored

private theorem probe_aux {z v r j i c a u t δ ε n : ℝ} {K : ℝ}
    (hn : 0 ≤ n) (hd : 0 < δ) (he : δ*K = ε/4)
    (hj : |j| ≤ K*n) (hc : |v| ≤ K) (ht : |t| ≤ K*n)
    (hr : |r-i+j*v| ≤ δ*|j|) (hiz : |i-(z+j*v)| ≤ ε/4*n)
    (hu : |u-i| ≤ ε/4*n) (htj : |t-j| ≤ δ*n) (ha : |a-v| ≤ δ)
    (hcur : c = u-t*a) :
    |r-z| ≤ ε*n ∧ |c-z| ≤ ε*n := by
  have hm : δ*(K*n) = ε/4*n := by rw [←mul_assoc,he]
  have hx : |t*(a-v)| ≤ ε/4*n := by
    rw [abs_mul,←hm,mul_comm δ]
    exact mul_le_mul ht ha (abs_nonneg _) (le_trans (abs_nonneg _) ht)
  have hy : |(t-j)*v| ≤ ε/4*n := by
    rw [abs_mul,←hm,mul_comm K,←mul_assoc]
    exact mul_le_mul htj hc (abs_nonneg _) (mul_nonneg hd.le hn)
  have hs := hr.trans (mul_le_mul_of_nonneg_left hj hd.le)
  rw [hm] at hs
  constructor
  · exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hs,abs_le.mp hiz])
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hx,abs_le.mp hy,hcur,abs_le.mp hu,abs_le.mp hiz])

theorem probes (h : Anchored x) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, N ≤ j.natAbs → |(j:ℝ)| ≤ C*n →
      ∀ z : ℝ, |z| ≤ C*n → ∃ i, |((system B).rank x j i:ℝ)-z| ≤ ε*n ∧
        |current x j i-z| ≤ ε*n := by
  let v := velocity x 0
  let K := |C|+|v|+1
  let δ := ε/4/K
  let D := |C|+|C| * |v|
  have hK : 0 < K := by unfold K; positivity
  have hd : 0 < δ := div_pos (by positivity) hK
  have hd' : δ*K = ε/4 := div_mul_cancel₀ _ hK.ne'
  obtain ⟨N,hp,hq⟩ := h.near δ hd
  refine ⟨N,?_⟩
  filter_upwards [hp.uniform hq D (show 0 < ε/4 by positivity),
    h.position_growth.uniform (D+ε/4) (show 0 < ε/4 by positivity),
    h.time_growth.uniform C (show 0 < min δ 1 by positivity)] with n hn hu ht j hj hj' z hz
  have h₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self C) h₀
  have hm : |z+j*v| ≤ D*n := by
    apply (abs_add_le ..).trans
    rw [abs_mul]
    dsimp only [D]
    linarith only [hz,h₁,mul_le_mul_of_nonneg_right (hj'.trans h₁) (abs_nonneg v)]
  obtain ⟨i,hi,hz'⟩ := hn _ hm
  have hi' : |(i:ℝ)| ≤ (D+ε/4)*n := by
    have h := abs_add_le ((i:ℝ)-(z+j*v)) (z+j*v)
    rw [sub_add_cancel] at h
    linarith only [h,hz',hm]
  specialize ht j (.inl hj')
  have ht' := ht.trans (mul_le_mul_of_nonneg_right (min_le_right ..) h₀)
  have hv : C ≤ K := by unfold K; linarith [abs_nonneg v,le_abs_self C]
  have hk : |time x j| ≤ K*n := by
    have h := abs_add_le (time x j-j) (j:ℝ)
    rw [sub_add_cancel] at h
    dsimp only [K]
    linarith only [h,ht',hj',h₁,mul_nonneg (abs_nonneg v) h₀]
  exact ⟨i,probe_aux h₀ hd hd' (hj'.trans (mul_le_mul_of_nonneg_right hv h₀))
    (show |v| ≤ K by unfold K; linarith [abs_nonneg C]) hk (hi.2 j hj) hz' (hu i (.inl hi'))
    (ht.trans (mul_le_mul_of_nonneg_right (min_le_left ..) h₀)) hi.1 rfl⟩

end Anchored
end Drawing
end Directions.BandGap.Lift.Rank.Wild
