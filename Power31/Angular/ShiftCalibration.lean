/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.RankTarget

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

namespace Table

variable {T : Table} {a n l i j k : ℕ} {H δ h t : ℝ}

theorem Shift.swap (s : T.Shift a n l H δ h i j) :
    T.Shift a n l H δ (-h) j i := by
  refine ⟨s.pair.swap,s.normal,by rw [abs_neg];exact s.small,s.precise,s.level,?_⟩
  rw [show T.f j - T.f i - -h = -(T.f i - T.f j - h) by ring,abs_neg]
  exact s.phase

theorem Shift.pull_near (s : T.Shift a n l H δ h i j) (hk : T.zone l i k)
    (ht : 0 ≤ t ∧ t ≤ 1) :
    |T.pull i j (T.v (T.y k)) t - (t+h)| ≤ 20 * δ := by
  refine (abs_sub_le _ (t+(T.f i - T.f j)) _).trans ?_
  rw [add_sub_add_left_eq_sub]
  linarith only [s.pair.near s.normal hk ht,s.level,s.phase]

theorem Shift.pull_bound (s : T.Shift a n l H δ h i j) (hk : T.zone l i k)
    (ht : 0 ≤ t ∧ t ≤ 1) :
    |T.pull i j (T.v (T.y k)) t - t| ≤ 1/20 := by
  refine (abs_sub_le _ (t+h) _).trans ?_
  rw [add_sub_cancel_left]
  linarith only [s.pull_near hk ht,s.precise,s.small]

theorem Shift.interior (s : T.Shift a n l H δ h i j) (hk : T.zone l i k)
    (ht : 1/4 ≤ t ∧ t ≤ 3/4) :
    0 < T.pull i j (T.v (T.y k)) t ∧ T.pull i j (T.v (T.y k)) t < 1 := by
  have hp := abs_le.mp (s.pull_bound hk (show 0 ≤ t ∧ t ≤ 1 by constructor <;> linarith))
  constructor <;> linarith

theorem Shift.into (s : T.Shift a n l H δ h i j) (hk : T.zone l i k)
    (ht : 1/4 ≤ T.f k ∧ T.f k ≤ 3/4) : T.across j k ∈ bar a n := by
  have hm := (T.validVelocity k).strict i j
  have h₀ := abs_le.mp (s.pull_bound hk (t:=0) (by norm_num))
  have h₁ := abs_le.mp (s.pull_bound hk (t:=1) (by norm_num))
  have he := s.pair.pull_across hk
  apply inside_of_between T.mono
  · rw [s.normal.start]
    exact hm.lt_iff_lt.mp (by linarith only [h₀,ht,he])
  rw [s.normal.stop]
  exact hm.lt_iff_lt.mp (by linarith only [h₁,ht,he])

/-- A comparison of a central rank test against the whole sample calibrates
the row ratio without any dependence on the bin resolution or the cap H. -/
theorem Shift.calibrate (s : T.Shift a n l H δ h i j) (hn : 10 ≤ n)
    (hf : flat T.f a n ≤ 1/10) (he : moveCost l H * T.E a n ≤ 1/40) :
    1/16 ≤ T.ratio a n l i j := by
  have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  obtain ⟨b,m,hb,hm,ht⟩ := s.normal.target (t:=1/2) (r:=1/10)
    (by norm_num) (by norm_num) le_rfl (by linarith)
  have hu := s.pair.transport (slice_bar b m)
    (show Slice (fun _ => True) from fun _ _ _ _ _ _ _ => trivial) (by
      intro k _ hk hm'
      have hh := abs_le.mp (ht k hm')
      exact ⟨s.into hk (by constructor <;> linarith only [hh,hf]),trivial⟩)
  rw [mass_bar hb] at hu
  have hv : 1/10 ≤ m/(n:ℝ) := (le_div_iff₀ hp).mpr hm
  have hr := mul_le_mul_of_nonneg_left (mass_le_one a n (fun _ => True)) s.pair.ratio_pos.le
  linarith only [he,hu,hv,hr]

end Table

end Directions.BandGap.Lift.Polar
