/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.MovingRamp
public import Power31.Angular.RampGuide
public import Power31.Angular.FirstRank

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

namespace Table

/-- An affine inverse to changing the row of a fixed column. -/
def pull (T : Table) (i j : ℕ) (v s : ℝ) :=
  T.f i + ((v - T.v (T.x j)) * (s-T.f i) -
    (T.v (T.y i) - T.v (T.x j))*(T.f j - T.f i)) / (v - T.v (T.x i))

def admissible (T : Table) (v : ℝ) := ∃ y ∈ T.Y, v = T.v y

structure Normal (T : Table) (a n : ℕ) : Prop where
  start : T.f a = 0
  stop : T.f (a+n) = 1

variable {T : Table} {i j k a n l : ℕ} {v w s t H ρ : ℝ}

theorem Normal.band (h : T.Normal a n) (hi : i ∈ bar a n) : 0 ≤ T.f i ∧ T.f i ≤ 1 := by
  rw [←h.start,←h.stop]
  exact ⟨T.mono (mem_bar.mp hi).1,T.mono (mem_bar.mp hi).2.le⟩

theorem Normal.rank (h : T.Normal a n) (hi : a ≤ i) (hi' : i ≤ a+n) :
    |T.f i - ((i:ℝ)-a)/n| ≤ flat T.f a n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  simpa only [rel,h.start,h.stop,sub_zero,div_one,Nat.cast_add,add_sub_cancel_left]
    using le_flat T.f a (show j ≤ n by omega)

theorem validVelocity (T : Table) (i : ℕ) : T.admissible (T.v (T.y i)) :=
  ⟨_,T.right i,rfl⟩

theorem admissible.bounds (hv : T.admissible v) (i : ℕ) :
    1/8 ≤ v-T.v (T.x i) ∧ v-T.v (T.x i) ≤ 1 := by
  obtain ⟨y,hy,rfl⟩ := hv
  exact T.width (T.left i) hy

theorem admissible.pos (hv : T.admissible v) (i : ℕ) : 0 < v-T.v (T.x i) :=
  lt_of_lt_of_le (by norm_num) (hv.bounds i).1

theorem admissible.identity (hv : T.admissible v) (i j : ℕ) (s : ℝ) :
    (v - T.v (T.x i))*(T.pull i j v s - T.f i) =
      (v - T.v (T.x j))*(s-T.f i) - (T.v (T.y i) - T.v (T.x j))*(T.f j - T.f i) := by
  rw [pull,add_sub_cancel_left,mul_div_cancel₀ _ (hv.pos i).ne']

theorem admissible.subtract (hv : T.admissible v) (i j : ℕ) (s t : ℝ) :
    (v - T.v (T.x i)) * (T.pull i j v t - T.pull i j v s) = (v-T.v (T.x j))*(t-s) := by
  linarith only [hv.identity i j s,hv.identity i j t]

theorem admissible.factor (hv : T.admissible v) (i j : ℕ) (s t : ℝ) :
    T.pull i j v t - T.pull i j v s = ((v-T.v (T.x j))/(v-T.v (T.x i)))*(t-s) := by
  rw [div_mul_eq_mul_div,eq_div_iff (hv.pos i).ne',mul_comm]
  exact hv.subtract i j s t

theorem admissible.strict (hv : T.admissible v) (i j : ℕ) : StrictMono (T.pull i j v) := by
  intro s t h
  apply sub_pos.mp
  rw [hv.factor]
  exact mul_pos (div_pos (hv.pos _) (hv.pos _)) (sub_pos.mpr h)

theorem admissible.thick (hv : T.admissible v) (i j : ℕ) (s : ℝ) (hρ : 0 < ρ) :
    ρ/4 ≤ T.pull i j v (s+ρ) - T.pull i j v (s-ρ) := by
  have ha : 1/8 ≤ (v-T.v (T.x j))/(v-T.v (T.x i)) := by
    rw [le_div_iff₀ (hv.pos i)]
    linarith only [(hv.bounds i).2,(hv.bounds j).1]
  rw [hv.factor]
  linarith only [mul_le_mul_of_nonneg_right ha hρ.le]

theorem Pair.pull_across (h : T.Pair a n l H i j) (hz : T.zone l i k) :
    T.pull i j (T.v (T.y k)) (T.f (T.across j k)) = T.f k := by
  have hv := T.validVelocity k
  apply (mul_left_cancel₀ (hv.pos i).ne')
  linarith only [h.rect hz,hv.identity i j (T.f (T.across j k))]

theorem admissible.affine (hv : T.admissible v) (i j : ℕ) (s : ℝ) :
    (v - T.v (T.x i)) * (T.pull i j v s - s) =
      (T.v (T.x i) - T.v (T.x j))*(s-T.f j) + (v-T.v (T.y i))*(T.f j-T.f i)
      - (v - T.v (T.x i))*(T.f j-T.f i) := by
  linarith only [hv.identity i j s]

end Table

end Directions.BandGap.Lift.Polar
