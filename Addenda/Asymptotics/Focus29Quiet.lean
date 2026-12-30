module

public import Addenda.Asymptotics.Focus29Wide

/-!
# Transferring the large-gap certificate

Use a positive unit at each marked center. A large gap close to the
center and bounded gaps on a wider interval let us compare the units
of two neighboring centers.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Steps Burst

variable {S U V : Finset ℝ} {μ d e a b : ℝ} {s : ℝ → ℝ}
    {H W C A L R M K i j : ℕ}


def Steady (S : Finset ℝ) (H C W : ℕ) (μ d : ℝ) : Prop :=
  d ∈ S ∧ 0 < μ ∧ Visible S H μ d ∧ ∀ i, Index S W d i → gap S μ i ≤ C

theorem Steady.transfer (hd : Steady S H C W μ d)
    (he : Steady S H C W (s e) e) (hl : rank S d+H ≤ rank S e+W)
    (hr : rank S e+H ≤ rank S d+W) :
    Visible S H ((C:ℝ)*μ) e := by
  obtain ⟨i,⟨hi,h₁,h₂⟩,hx⟩ := hd.2.2.1
  have hm := he.2.1
  have hh := he.2.2.2 i ⟨hi,by omega,by omega⟩
  have hu : s e ≤ (C:ℝ)*μ := by
    unfold gap at hh hx
    linarith only [mul_le_mul_of_nonneg_left hh hd.2.1.le,mul_le_mul_of_nonneg_left hx hm.le]
  obtain ⟨j,hj,hy⟩ := he.2.2.1
  exact ⟨j,hj,hy.trans (mul_le_mul_of_nonneg_right hu
    (sub_nonneg.mpr (dir_mono (Nat.le_succ _) hj.1)))⟩

theorem Steady.calm (hd : Steady S H C W μ d) (hl : M ≤ W) :
    Calm S C M μ d := by
  have aux (i j : ℕ) (hi : rank S d ≤ i+W) (hj : j ≤ rank S d+W)
      (hs : j < S.card) (hij : i ≤ j) :
      μ*(dir S j-dir S i) ≤ (C:ℝ)*((j:ℝ)-i) := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have hh := hd.2.2.2 j ⟨hs,by omega,by omega⟩
      unfold gap at hh
      rw [Nat.cast_succ]
      linarith only [hh,ih (by omega) (by omega)]
  intro l hm a ha hu hv
  have h := hd.1
  have hpos := hd.2.1
  rcases le_total (rank S d) (rank S a) with h'|h'
  · have hh := aux _ _ (Nat.le_add_right _ _) (hu.trans (Nat.add_le_add_left
      (hm.trans hl) _)) (rank_lt ha) h'
    rw [dir_rank ha,dir_rank h] at hh
    rw [abs_of_nonneg (mul_nonneg hpos.le (sub_nonneg.mpr (ordered h ha h')))]
    exact hh.trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (by exact_mod_cast hu))
      (Nat.cast_nonneg _))
  have hh := aux _ _ (hv.trans (Nat.add_le_add_left (hm.trans hl) _))
    (Nat.le_add_right _ _) (rank_lt h) h'
  rw [dir_rank ha,dir_rank h] at hh
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hpos.le
    (sub_nonpos.mpr (ordered ha h h'))),← mul_neg,neg_sub]
  exact hh.trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (by exact_mod_cast hv))
    (Nat.cast_nonneg _))

end Directions.BandGap.Escape28.Clock.Focus
