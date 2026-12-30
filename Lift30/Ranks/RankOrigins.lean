/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankRecords

/-!
# The same comparison constants work at every spatial origin
-/

@[expose] public section
noncomputable section
open Filter Function
open scoped Classical

namespace Directions.BandGap.Lift.Rank

def sampleTime (τ : ℤ → ℝ) (K n : ℕ) := τ ((K*n:ℕ):ℤ)

def shifted (u : ℤ → ℝ) (i : ℤ) (n : ℕ) := u (i+n)

structure Comparison (u τ : ℤ → ℝ) (K C : ℕ) : Prop where
  pos : 0 < C
  lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c*sampleTime τ K n ≤ u n-u 0
  upper : ∀ i : ℤ, ∀ᶠ n : ℕ in atTop, u (i+n)-u i ≤ C*sampleTime τ K n

variable {d : Diagram} {x u τ v : ℤ → ℝ}

theorem Track.all_origins (h : Track d x u τ v) (hi : Injective v)
    (ht : Tendsto τ atTop atTop) : ∃ K C, Comparison u τ K C := by
  obtain ⟨K,hK,c,C,hc,hC,hb⟩ := h.comparable hi ht
  obtain ⟨M,hM⟩ := exists_nat_gt (C+1)
  have hK' := Nat.mul_pos hK (show 0 < 2 by decide)
  obtain ⟨i,j,hd,hd'⟩ := h.small_pair hi (div_pos zero_lt_one
    (show 0 < ((K*2:ℕ):ℝ) by exact_mod_cast hK'))
  obtain ⟨a,ha,ha'⟩ := h.compare_lower ht hK' hd hd'
  have hm : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide)) tendsto_id
  have ht' : Tendsto (sampleTime τ (K*2)) atTop atTop := by
    have hu : Tendsto (fun n : ℕ => K*2*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hK') tendsto_id
    exact ht.comp (tendsto_natCast_atTop_atTop.comp hu)
  refine ⟨K*2,M,by exact_mod_cast (show 0 < (M:ℝ) by linarith),⟨a,ha,ha'⟩,?_⟩
  intro k
  filter_upwards [hm.eventually hb,eventually_ge_atTop k.toNat,
    ht'.eventually (eventually_ge_atTop (max (u 0-u k) 0))] with n hn hk hh
  have hu := h.position (show k+n ≤ ((2*n:ℕ):ℤ) by omega)
  have hb' := hn.2
  rw [← mul_assoc] at hb'
  obtain ⟨hh₁,hh₂⟩ := max_le_iff.mp hh
  unfold sampleTime at *
  linarith only [hu,hb',hh₁,mul_le_mul_of_nonneg_right hM.le hh₂]

end Directions.BandGap.Lift.Rank
