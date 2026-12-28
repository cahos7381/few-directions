module

public import Directions.Reduction.CanopyMargin

/-!
# A uniform upper bound on a fixed parameter disk at the reference view
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Canopy

open Filter MeasureTheory Frost Fekete BandGap
open scoped Classical Topology
variable {Q R S T : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β : ℝ} {φ ψ : ℕ → ℕ} {x v : ℂ} {b : ℕ → ℕ}


open HarmonicView
variable {ε r : ℝ}

theorem form_move {z : ℂ} (hz : ‖z‖=1) :
    |‖Bearing.form v z‖-1| ≤ ‖v-I‖ := by
  have ha : ‖I*z‖=1 := by simp [hz]
  have he : Bearing.form v z - I*z = ((v-I)*z+(v-I))/2 := by
    unfold Bearing.form
    ring
  have hb := abs_norm_sub_norm_le (Bearing.form v z) (I*z)
  rw [ha,he,norm_div] at hb
  have hi := norm_add_le ((v-I)*z) (v-I)
  rw [norm_mul,hz,mul_one] at hi
  norm_num at hb
  linarith

theorem log_margin (he : 0<ε) : ∃ r : ℝ, 0<r ∧ r<1 ∧
    ∀ v : ℂ, ‖v-I‖≤r → ∀ z : ℂ, ‖z‖=1 → |Bearing.kernel v z|≤ε := by
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp
    (Real.continuousAt_log (x:=1) one_ne_zero) ε he
  refine ⟨min (δ/2) (1/2),by positivity,lt_of_le_of_lt (min_le_right ..) (by norm_num),
    fun v hv z hz => ?_⟩
  have ht := hh (x:=‖Bearing.form v z‖) (by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt ((form_move hz).trans (hv.trans (min_le_left ..)))
      (half_lt_self hδ))
  simpa [Real.dist_eq,Bearing.kernel] using ht.le

theorem ring_bound [IsFiniteMeasure Λ] (hl : OnRing Λ)
    (hm : Λ.real Set.univ≤3/2) (he : 0<ε)
    (h : ∀ z : ℂ, ‖z‖=1 → |Bearing.kernel v z|≤ε) :
    |Bearing.potential Λ v| ≤ ε*(3/2) := by
  rw [← Real.norm_eq_abs]
  exact le_trans (norm_integral_le_of_norm_le_const
    (hl.mono fun z hz => (Real.norm_eq_abs _).le.trans (h z hz)))
    (mul_le_mul_of_nonneg_left hm he.le)

theorem disk_field [IsProbabilityMeasure μ] (h : Cloud atTop Q Q μ C α B)
    (hd : DirectionLaw Q Λ) {p : ℂ} (hm : ∀ x, U μ I p ≤ U μ I x)
    (he : 0<ε) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ ∀ v : ℂ, ‖v-I‖≤r → v.im≠0 ∧
      ∀ x, Bearing.cubicField μ Λ v x ≤ Bearing.cubicField μ Λ I p + ε := by
  have : IsFiniteMeasure Λ := hd.finite
  have he' : 0<ε/8 := by positivity
  obtain ⟨r,hr,h1,hl⟩ := log_margin he'
  refine ⟨r,hr,h1,fun v hv => ?_⟩
  have hn : v.im≠0 := by
    intro hn
    have ht := (Complex.abs_im_le_norm (v-I)).trans hv
    simp [hn] at ht
    linarith
  refine ⟨hn,fun x => ?_⟩
  have ht := ring_bound hd.unit hd.mass he' (hl v hv)
  have := visible_probability (μ:=μ) x
  have hk := ring_bound (eye_ring h x) (by norm_num) he' (hl v hv)
  rw [eye_potential h hn] at hk
  rw [Bearing.cubicField,Bearing.cubicField,view_origin hd.unit]
  linarith only [abs_le.mp ht, abs_le.mp hk, hm x]

end Canopy

end Directions
