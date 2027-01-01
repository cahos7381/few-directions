/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.RampBound

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {a b m n i j : ℕ} {f : ℕ → ℝ} {t : ℝ} {P : ℕ → Prop}

theorem initial_count (h : Inside a n b m)
    (hP : ∀ i j, i ≤ j → P j → P i) (hb : P b) (hm : ¬P (b+m)) :
    ∃ r < m, P (b+r) ∧ ¬P (b+(r+1)) ∧ hits P a n = (b:ℝ)+r+1-a := by
  have hp : 0 < m := by
    by_contra! hu
    rw [Nat.eq_zero_of_le_zero hu,add_zero] at hm
    exact hm hb
  let F := (range m).filter fun r => P (b+r)
  have hf : F.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr hp,by simpa using hb⟩⟩
  let r := F.max' hf
  have hr : r ∈ F := max'_mem ..
  obtain ⟨hu,hv⟩ := mem_filter.mp hr
  have hr' := mem_range.mp hu
  have hq : ¬P (b+(r+1)) := by
    intro h'
    by_cases hh : r+1 < m
    · have hh' : r+1 ≤ r := le_max' F _ (mem_filter.mpr ⟨mem_range.mpr hh,h'⟩)
      omega
    exact hm (by rwa [show m=r+1 by omega])
  refine ⟨r,hr',hv,hq,?_⟩
  have he : (bar a n).filter P = bar a (b+r+1-a) := by
    have hl := h.left
    have hr'' := h.right
    ext k
    rw [mem_filter,mem_bar,mem_bar]
    constructor
    · rintro ⟨⟨hl',_⟩,hk⟩
      exact ⟨hl',by have : ¬b+(r+1) ≤ k := fun hu => hq (hP _ _ hu hk);omega⟩
    rintro ⟨hk,hk'⟩
    exact ⟨⟨hk,by omega⟩,hP k _ (by omega) hv⟩
  unfold hits
  rw [he,bar_size,Nat.cast_sub (by have := h.left;omega),Nat.cast_add,Nat.cast_add,Nat.cast_one]

/-- The affine approximation in the ambient cumulative coordinates. -/
def guide (f : ℕ → ℝ) (a n b m : ℕ) (t : ℝ) :=
  ((b:ℝ)-a)/n + (m/(n:ℝ)) * rel f b m t

def allowance (f : ℕ → ℝ) (n b m : ℕ) :=
  (m/(n:ℝ))*flat f b m + 1/n

theorem allowance_nonneg (f : ℕ → ℝ) (n b m : ℕ) : 0 ≤ allowance f n b m :=
  add_nonneg (mul_nonneg (by positivity) (flat_nonneg ..)) (by positivity)

theorem rel_mono (hf : Monotone f) (b m : ℕ) : Monotone (rel f b m) :=
  fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub h le_rfl)
    (sub_nonneg.mpr (hf (Nat.le_add_right b m)))

theorem guide_mono (hf : Monotone f) (a n b m : ℕ) : Monotone (guide f a n b m) := by
  intro s t h
  unfold guide
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (rel_mono hf b m h) (by positivity))

theorem guide_rank (f : ℕ → ℝ) (a n : ℕ) (hb : b ≤ i) (hi : i ≤ b+m) (hm : 0 < m) :
    |guide f a n b m (f i) - ((i:ℝ)-a)/n| ≤ (m/(n:ℝ))*flat f b m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have he : guide f a n b m (f (b+j)) - ((↑(b+j:ℕ):ℝ)-a)/n =
      m/(n:ℝ) * (rel f b m (f (b+j)) - j/(m:ℝ)) := by
    rw [guide,Nat.cast_add,mul_sub,div_mul_div_comm,mul_comm (n:ℝ),
      mul_div_mul_left _ _ hp.ne']
    ring
  rw [he,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ m/(n:ℝ) by positivity)]
  exact mul_le_mul_of_nonneg_left (le_flat _ _ (by omega)) (by positivity)

theorem cdf_near (hf : Monotone f) (h : Inside a n b m)
    (hP : ∀ i j, i ≤ j → P j → P i) (hb : P b) (hm : ¬P (b+m))
    (hl : ∀ i, P i → f i ≤ t) (hr : ∀ i, ¬P i → t ≤ f i) :
    |mass a n P - guide f a n b m t| ≤ allowance f n b m := by
  obtain ⟨r,hr',hu,hv,he⟩ := initial_count h hP hb hm
  have hp : 0 < m := by omega
  have h₀ := guide_mono hf a n b m (hl _ hu)
  have h₁ := guide_mono hf a n b m (hr _ hv)
  have h₂ := guide_rank f a n (Nat.le_add_right b r) (show b+r ≤ b+m by omega) hp
  have h₃ := guide_rank f a n (Nat.le_add_right b (r+1)) (show b+(r+1) ≤ b+m by omega) hp
  rw [mass,he,allowance,abs_le]
  simp only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv] at h₂ h₃ ⊢
  constructor <;> linarith only [h₀,h₁,abs_le.mp h₂,abs_le.mp h₃,
    show 0 ≤ (n:ℝ)⁻¹ by positivity]

end Directions.BandGap.Lift.Polar
