module

public import Directions.Rigidity.Mantle27LandscapeAway

/-!
# Uniform first-order field control over a whole slope interval
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Plex Real
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {s h L B : ℝ} {p q z w : ℂ}
variable {A D f g : ℂ → ℝ} {b : ℝ} {F : ℂ → ℂ} {r : ℕ → ℂ → ℝ}

open scoped ComplexConjugate
variable {W : Set ℝ} {R M ε t : ℝ}

structure Quiet (F : ℂ → ℂ) (B : ℝ) (W : Set ℝ) : Prop where
  error : ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ e t ∧ ∀ s ∈ W, ∀ h ∈ Ioc (0:ℝ) t, ∀ x : ℂ, ‖x‖ ≤ B →
      ‖externalAt F (liftZ s h) x - externalAt F s x‖ ≤ h*e t

def slopeErrors (F : ℂ → ℂ) (B : ℝ) (W : Set ℝ) (t : ℝ) : Set ℝ :=
  insert 0 {y | ∃ s ∈ W, ∃ h ∈ Ioc (0:ℝ) t, ∃ x : ℂ, ‖x‖ ≤ B ∧
    y = ‖externalAt F (liftZ s h) x - externalAt F s x‖/h}

theorem slopeErrors_bound
    (hf : DifferentiableOn ℂ F (Metric.ball 0 R))
    (hs : ∀ z : ℂ, ‖z‖ < R → F (conj z) = conj (F z))
    (hm : ∀ s ∈ W, |s| ≤ M) (hR : B*M+B < R) (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ slopeErrors F B W t, y ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    (normal_increment_uniform hf hs hR (div_pos he hB))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (div_pos hδ hB))]
    with t ht y hy
  rcases hy with rfl|⟨s,hS,h,hh,x,hx,rfl⟩
  · exact he.le
  have h₁ := (Complex.abs_re_le_norm x).trans hx
  have h₂ := (Complex.abs_im_le_norm x).trans hx
  have h₃ : |x.re*s-x.im| ≤ B*M + B := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul h₁ (hm _ hS) (abs_nonneg _) hB.le) h₂
  have h₄ : |x.re*h| ≤ h*B := by
    rw [abs_mul,abs_of_pos hh.1,mul_comm]
    exact mul_le_mul_of_nonneg_left h₁ hh.1.le
  have h₅ : dist (x.re*h) 0 < δ := by
    rw [Real.dist_eq,sub_zero]
    exact h₄.trans_lt ((lt_div_iff₀ hB).mp (hh.2.trans_lt ht))
  rw [div_le_iff₀ hh.1,Real.norm_eq_abs,externalAt,externalAt,project_vertical,project_horizontal]
  exact (hd h₅ _ h₃).trans ((mul_le_mul_of_nonneg_left h₄ (div_pos he hB).le).trans_eq
    (by field_simp))

theorem quiet_of_disk
    (hf : DifferentiableOn ℂ F (Metric.ball 0 R))
    (hs : ∀ z : ℂ, ‖z‖ < R → F (conj z) = conj (F z))
    (hm : ∀ s ∈ W, |s| ≤ M) (hR : B*M+B < R) (hB : 0 < B) :
    Quiet F B W := by
  have hm₀ (t : ℝ) : 0 ∈ slopeErrors F B W t := mem_insert _ _
  have hb {ε : ℝ} (he : 0 < ε) := slopeErrors_bound hf hs hm hR hB he
  refine ⟨fun t => sSup (slopeErrors F B W t),?_,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hb (half_pos he)] with t ht
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (le_csSup ⟨_,ht⟩ (hm₀ t))]
    exact (csSup_le ⟨_,hm₀ t⟩ ht).trans_lt (half_lt_self he)
  filter_upwards [hb zero_lt_one] with t ht
  refine ⟨le_csSup ⟨_,ht⟩ (hm₀ t),fun s hs h hh x hx => ?_⟩
  rw [mul_comm,← div_le_iff₀ hh.1]
  exact le_csSup ⟨_,ht⟩ (Or.inr ⟨s,hs,h,hh,x,hx,rfl⟩)

end Directions.Mantle
