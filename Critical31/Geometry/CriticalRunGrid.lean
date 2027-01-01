/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalFour

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Consecutive unit pairs determine a half-integer angular grid. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

namespace Run

theorem grid (h : Run P j) (g : Front P) (hz : t ∈ angles P) (hl : 0 ≤ t) (hu : t ≤ j) :
    ∃ n : ℕ, 2*t = n := by
  induction j with
  | zero =>
    rw [Nat.cast_zero] at hu
    exact ⟨0,by simp [hu.antisymm hl]⟩
  | succ j ih =>
    rw [Nat.cast_succ] at hu
    rcases le_or_gt t (j:ℝ) with hh|hh
    · exact ih (h.start (by omega)) hh
    rcases hu.eq_or_lt with he|he
    · exact ⟨2*(j+1),by push_cast;linarith⟩
    have ha := h.row j (by omega)
    have hb := h.row (j+1) le_rfl
    rw [Nat.cast_add,Nat.cast_one] at hb
    have e := h.steps j (by omega)
    have hg := mix_lt e.lt zero_lt_one zero_lt_one
    have hm := g.only e ha.1 hb.1 hz (mix_chord ha.1.one hb.minus) hh he hg.1 hg.2
    refine ⟨2*j+1,?_⟩
    rw [hm,mix]
    push_cast
    ring

def sample (i : ℕ) (t u : ℝ) := mix i 1 t u

theorem sample_eq (i : ℕ) (t u : ℝ) : sample i t u = (i+t*u)/(1+u) := by
  rw [sample,mix,mul_one]

theorem sample_hit (h : Run P j) (e : Adjacent P j t) (hu : a ∈ upper P t) (hi : i ≤ j) :
    sample i t a ∈ angles P ∧ 0 < sample i t a ∧ sample i t a < t := by
  have ht : (i:ℝ) < t := (Nat.cast_le.mpr hi).trans_lt e.lt
  have hg := mix_lt ht zero_lt_one (upper_pos hu)
  exact ⟨mix_chord' (h.row i hi).minus hu,(Nat.cast_nonneg _).trans_lt hg.1,hg.2⟩

theorem sample_strict (hi : i < j) (hu : a ∈ upper P t) : sample i t a < sample j t a :=
  Front.mix_left_strict (Nat.cast_lt.mpr hi) zero_lt_one (upper_pos hu) _

theorem sample_lt (e : Adjacent P j t) (ha : a ∈ upper P t) (hb : b ∈ upper P t) :
    sample j t a < sample j t b ↔ a < b := by
  rw [sample_eq,sample_eq,div_lt_div_iff₀ (add_pos zero_lt_one (upper_pos ha))
    (add_pos zero_lt_one (upper_pos hb))]
  apply Iff.trans _ (mul_lt_mul_iff_right₀ (sub_pos.mpr e.lt))
  constructor <;> intro h <;> linarith

theorem sample_repr (h : Run P j) (g : Front P) (e : Adjacent P j t)
    (ha : a ∈ upper P t) (hi : i < j) (hz : (j:ℝ) < sample i t a) :
    ∃ b ∈ upper P t, b < a ∧ sample i t a = sample j t b := by
  have hh := h.sample_hit e ha hi.le
  obtain ⟨x,hx,b,hb,he⟩ := segment_repr (g.filled e) hh.1 hz hh.2.2
  rw [(h.row j le_rfl).2,mem_singleton] at hx
  rw [hx] at he
  exact ⟨_,hb,(sample_lt e hb ha).mp (he.symm.trans_lt (sample_strict hi ha)),he⟩

theorem sample_bound (h : Run P j) (g : Front P) (e : Adjacent P j t)
    (ha : a ∈ upper P t) (hi : i < j) (hm : idx (upper P t) a ≤ 1)
    (hl : idx (upper P t) a = 0 ∨ i+1 < j) : sample i t a ≤ j := by
  by_contra! hz
  obtain ⟨x,hx,hh,he⟩ := h.sample_repr g e ha hi hz
  have h₁ := idx_incr hx hh
  rcases hl with hl|hl
  · omega
  have hg := sample_strict (by omega : i < i+1) ha
  obtain ⟨y,hy,hh',he'⟩ := h.sample_repr g e ha hl (hz.trans hg)
  rw [he,he'] at hg
  have := idx_incr hx ((sample_lt e hx hy).mp hg)
  have := idx_incr hy hh'
  omega

theorem sample_grid (h : Run P j) (g : Front P) (e : Adjacent P j t)
    (ha : a ∈ upper P t) (hi : i+1 < j) (hm : idx (upper P t) a ≤ 1) :
    ∃ n : ℕ, 2 * (i + t*a) = n * (1+a) := by
  have hl := h.sample_hit e ha (show i ≤ j by omega)
  have he := h.sample_bound g e ha (by omega : i < j) hm (Or.inr hi)
  obtain ⟨n,hn⟩ := h.grid g hl.1 hl.2.1.le he
  rw [sample_eq,←mul_div_assoc,div_eq_iff (add_pos zero_lt_one (upper_pos ha)).ne'] at hn
  exact ⟨n,hn⟩

end Run

end Directions.Critical
