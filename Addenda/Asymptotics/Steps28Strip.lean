module

public import Addenda.Asymptotics.Steps28Sequence

/-!
# A strip obstruction for a finite list of real generators

The crossing times and the differences of two crossing times seen from a
common anchor have short integral expressions. We only use the difference
condition when two targets have equal velocities.
-/

@[expose] public section
noncomputable section

open Finset Filter

namespace Directions.BandGap.Escape28.Clock.Steps

variable {α : Type} [Fintype α] {g : α → ℝ} {x y : ℕ → ℝ} {I T : Finset ℕ}
  {δ B r : ℝ} {N D R i j : ℕ}

def Short (g : α → ℝ) (r : ℝ) :=
  ∃ m : α → ℤ, word g m = r ∧ ∀ i, |(m i:ℝ)| ≤ |r|

theorem Short.boxed (h : Short g r) (hr : |r| ≤ R) : InBox g R r := by
  obtain ⟨m,he,hm⟩ := h
  refine ⟨m,fun i => ?_,he⟩
  have hh := (hm i).trans hr
  rw [← Int.cast_abs,← Nat.cast_natAbs] at hh
  exact_mod_cast hh

def time (x y : ℕ → ℝ) (i j : ℕ) := (y i-y j)/(x i-x j)

structure Expressed (g : α → ℝ) (x y : ℕ → ℝ) : Prop where
  direct : ∀ i j, x i ≠ x j → Short g (time x y i j)
  common : ∀ i l j, x i ≠ x j → x i = x l → Short g (time x y i j-time x y l j)

theorem pos_gap (hδ : 0 < δ) (hi : δ ≤ |x i-x j|) : x i ≠ x j :=
  sub_ne_zero.mp (abs_pos.mp (hδ.trans_le hi))

theorem observation (hs : Expressed g x y) (hδ : 0 < δ)
    (hx : ∀ j ∈ I, δ ≤ |x i-x j|) (hy : ∀ j ∈ I, |y i-y j| ≤ R*δ) :
    Observed g x y I R (x i) := by
  refine ⟨y i,-1,Or.inr (by norm_num),fun j hj => ?_⟩
  have h := hx j hj
  have hn := pos_gap hδ h
  refine ⟨time x y i j,?_,(hs.direct i j hn).boxed ?_⟩
  · rw [time,mul_div_cancel₀ _ (sub_ne_zero.mpr hn)]
    ring
  rw [time,abs_div]
  exact (div_le_iff₀ (hδ.trans_le h)).mpr ((hy j hj).trans
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))

theorem difference (hs : Expressed g x y) (hδ : 0 < δ)
    (hx : ∀ j ∈ I, δ ≤ |x i-x j|) (he : x i = x j)
    (hd : y i ≠ y j) (hy : |y i-y j| ≤ R*δ) :
    Observed g x y I R (x i) := by
  refine ⟨y i-y j,0,Or.inl (sub_ne_zero.mpr hd),fun l hl => ?_⟩
  have h := hx l hl
  have hn := pos_gap hδ h
  have ha := hs.common i j l hn he
  have eq : time x y i l-time x y j l = (y i-y j)/(x i-x l) := by
    rw [time,time,← he,← sub_div,sub_sub_sub_cancel_right]
  rw [eq] at ha
  refine ⟨_,?_,ha.boxed ?_⟩
  · rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hn),zero_mul,add_zero]
  rw [abs_div]
  exact (div_le_iff₀ (hδ.trans_le h)).mpr (hy.trans
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))

theorem same_bin (u v : ℝ) (hh : (⌊u/δ⌋-⌊v/δ⌋).natAbs < R) (hd : 0 < δ) :
    |u-v| ≤ R*δ := by
  have hm : |((⌊u/δ⌋:ℝ) - ⌊v/δ⌋)| + 1 ≤ R := by
    rw [← Int.cast_sub,← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast hh
  rw [← div_le_iff₀ hd,← abs_of_pos hd,← abs_div,sub_div]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (le_sub_iff_add_le.mpr hm)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,Int.floor_le (u/δ),Int.lt_floor_add_one (u/δ),
    Int.floor_le (v/δ),Int.lt_floor_add_one (v/δ)]

theorem far_bound (hb : 0 < B) (hd : 0 < δ)
    (hy : ∀ i, |y i| ≤ B*(i+1:ℝ)) (hD : 2*B ≤ D*δ)
    (hi : i < N) :
    ⌊y i / δ⌋.natAbs ≤ D*N ∧ ∀ j < N, |y i-y j| ≤ ((D*N:ℕ):ℝ)*δ := by
  have he (j) (hj : j < N) : |y j| ≤ B*N :=
    (hy j).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hj : (j:ℝ)+1 ≤ N) hb.le)
  have hu : B*N + B*N ≤ ((D*N:ℕ):ℝ)*δ := by
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α:=ℝ) N)]
  refine ⟨?_,fun j hj => (abs_sub ..).trans ((add_le_add (he i hi) (he j hj)).trans hu)⟩
  have hh : |y i/δ| ≤ ((D*N:ℕ):ℝ) := by
    rw [abs_div,abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr ((he i hi).trans
      ((le_add_of_nonneg_right (by positivity : 0 ≤ B*(N:ℝ))).trans hu))
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  have hl : -((D*N:ℕ):ℤ) ≤ ⌊y i/δ⌋ := Int.le_floor.mpr (by rw [Int.cast_neg,Int.cast_natCast]; exact h₁)
  have hr : ⌊y i/δ⌋ ≤ ((D*N:ℕ):ℤ) := by
    have := (Int.floor_le _).trans h₂
    exact_mod_cast this
  omega

end Directions.BandGap.Escape28.Clock.Steps
