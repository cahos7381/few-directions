module

public import Directions.Rotation.Kinetic27Envelope

/-!
# A one-dimensional pointwise differentiability lemma
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology

variable {f : ℝ → ℝ} {n : ℕ} {x y K δ : ℝ}

abbrev uniformClock (n : ℕ) : Measure ℝ := volume.restrict (Ioc (-(n:ℝ)) n)

theorem uniform_cdf (hx : |x| ≤ (n:ℝ)) :
    lineCDF (uniformClock n) x = x+n := by
  have h := abs_le.mp hx
  rw [lineCDF,uniformClock,measureReal_restrict_apply measurableSet_Iic,
    inter_comm,Ioc_inter_Iic,min_eq_right h.2,Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr h.1),sub_neg_eq_add]

theorem uniform_lower (hx : |x|+1 ≤ (n:ℝ)) (hd : 0 < δ) (hu : δ ≤ 1) (y : ℝ) :
    min |y-x| δ ≤ |lineCDF (uniformClock n) y - lineCDF (uniformClock n) x| := by
  have hb : |x| ≤ (n:ℝ) := by linarith
  by_cases hy : |y-x| ≤ δ
  · have hy' : |y| ≤ (n:ℝ) := by linarith only [abs_sub_abs_le_abs_sub y x,hy,hx,hu]
    rw [min_eq_left hy,uniform_cdf hy',uniform_cdf hb,add_sub_add_right_eq_sub]
  rw [min_eq_right (le_of_not_ge hy)]
  rw [abs_le] at hy
  rcases not_and_or.mp hy with h|h
  · have h₁ := lineCDF_mono (uniformClock n) (show y ≤ x-δ by linarith)
    have h₂ : |x-δ| ≤ (n:ℝ) := by rw [abs_le]; constructor <;> linarith [abs_le.mp hb,neg_le_abs x]
    rw [uniform_cdf h₂] at h₁
    rw [uniform_cdf hb]
    exact (show δ ≤ - (lineCDF (uniformClock n) y - (x+n)) by linarith only [h₁]).trans
      (neg_le_abs _)
  · have h₁ := lineCDF_mono (uniformClock n) (show x+δ ≤ y by linarith)
    have h₂ : |x+δ| ≤ (n:ℝ) := by rw [abs_le]; constructor <;> linarith [abs_le.mp hb,le_abs_self x]
    rw [uniform_cdf h₂] at h₁
    rw [uniform_cdf hb]
    exact (show δ ≤ lineCDF (uniformClock n) y - (x+n) by linarith only [h₁]).trans
      (le_abs_self _)

def truncate (n : ℕ) (f : ℝ → ℝ) (x : ℝ) := max (-(n:ℝ)) (min n (f x))

theorem truncate_bound (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : |truncate n f x| ≤ n := by
  rw [truncate,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩

theorem truncate_eq (hx : |f x| ≤ n) : truncate n f x = f x := by
  rw [truncate,min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]

def LocallyBoundedSlope (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ y in 𝓝 x, |f y - f x| ≤ K*|y-x|

theorem LocallyBoundedSlope.continuousAt (h : LocallyBoundedSlope f x) : ContinuousAt f x := by
  obtain ⟨K,hK,h⟩ := h
  rw [Metric.continuousAt_iff]
  intro ε he
  obtain ⟨δ,hd,hh⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨min δ (ε/K),lt_min hd (div_pos he hK),fun y hy => ?_⟩
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy
  rw [Real.dist_eq] at hy₂ ⊢
  exact (hh hy₁).trans_lt ((lt_div_iff₀' hK).mp hy₂)

theorem LocallyBoundedSlope.global (h : LocallyBoundedSlope f x)
    (hx : |x|+1 ≤ (n:ℝ)) (hf : |f x| < n) :
    ∃ C : ℝ, ∀ y, |truncate n f y-truncate n f x| ≤
      C*|lineCDF (uniformClock n) y-lineCDF (uniformClock n) x| := by
  have hu := h.continuousAt.abs.eventually (eventually_lt_nhds hf)
  obtain ⟨K,hK,h⟩ := h
  obtain ⟨δ,hd,hh⟩ := Metric.eventually_nhds_iff.mp (hu.and h)
  let r := min δ 1
  have hr : 0 < r := lt_min hd one_pos
  let C := max K (2*n/r)
  have hc : 0 ≤ C := hK.le.trans (le_max_left _ _)
  refine ⟨C,fun y => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (uniform_lower hx hr (min_le_right _ _) y) hc)
  rcases lt_or_ge |y-x| r with hy|hy
  · have h' := hh (y := y) (by rw [Real.dist_eq]; exact hy.trans_le (min_le_left _ _))
    rw [min_eq_left hy.le,truncate_eq h'.1.le,truncate_eq hf.le]
    exact h'.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  rw [min_eq_right hy]
  have h' : 2*n ≤ C*r := (div_le_iff₀ hr).mp (le_max_right _ _)
  linarith only [abs_sub (truncate n f y) (truncate n f x),truncate_bound n f y,
    truncate_bound n f x,h']

/-- No measurability hypothesis on the chosen representative is needed. -/
theorem ae_derivative_at_bounded_slope (f : ℝ → ℝ) :
    ∀ᵐ x : ℝ, LocallyBoundedSlope f x → HasDerivAt f (deriv f x) x := by
  have h (n : ℕ) := pointwise_differentiable (σ := uniformClock n)
    Measure.absolutelyContinuous_restrict (truncate_bound n f)
  filter_upwards [ae_all_iff.mpr h] with x hx
  intro hf
  obtain ⟨n,hn⟩ := exists_nat_gt (max (|x|+1) |f x|)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  have hd := hx n (hf.global h₁.le h₂)
  have he : f =ᶠ[𝓝 x] truncate n f := by
    filter_upwards [hf.continuousAt.abs.eventually (eventually_lt_nhds h₂)] with y hy
    exact (truncate_eq hy.le).symm
  exact (hd.congr_of_eventuallyEq he).differentiableAt.hasDerivAt

end Directions.Kinetic
