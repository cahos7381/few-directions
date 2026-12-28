module

public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Directions.Reduction.Mantle27Comparison

/-!
# A countable family of real polynomial densities
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {R M : ℝ}

/-- Lebesgue measure on the interval carrying an auxiliary polynomial density. -/
abbrev intervalCap (R : ℝ) := (volume : Measure ℝ).restrict (Icc (-R) R)

/-- No coefficient field is required. A countable dense set suffices to choose
one common set of admissible real slopes for all external fields. -/
theorem countable_uniform_polynomials (R : ℝ) :
    ∃ S : Set (Polynomial ℝ), S.Countable ∧
      ∀ (f : ℝ → ℝ), Continuous f → ∀ ε : ℝ, 0 < ε →
        ∃ p ∈ S, ∀ x ∈ Icc (-R) R, |p.eval x - f x| < ε := by
  let E := Icc (-R) R
  let F := fun p : Polynomial ℝ => p.toContinuousMapOn E
  obtain ⟨T,hT,hsub,hd⟩ := TopologicalSpace.exists_countable_dense_subset (range F)
  have hc : ∀ y : T, ∃ p : Polynomial ℝ, F p = y.val := fun y => hsub y.property
  choose P hP using hc
  let := hT.to_subtype
  refine ⟨range P,countable_range P,?_⟩
  intro f hf ε hε
  let g : C(↥E,ℝ) := ⟨fun x => f x,hf.comp continuous_subtypeVal⟩
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap (-R) R g (ε/2) (by positivity)
  obtain ⟨y,hy,hpy⟩ := Metric.mem_closure_iff.mp (hd (mem_range_self p)) (ε/2) (by positivity)
  let z : T := ⟨y,hy⟩
  refine ⟨P z,mem_range_self _,?_⟩
  have h : ‖F (P z) - g‖ < ε := by
    rw [hP z,← dist_eq_norm]
    change dist y g < ε
    have h₁ : dist (F p) g < ε/2 := by rwa [dist_eq_norm]
    have h₂ := dist_triangle y (F p) g
    rw [dist_comm y (F p)] at h₂
    linarith only [hpy,h₁,h₂]
  intro x hx
  exact (ContinuousMap.norm_lt_iff _ hε).mp h ⟨x,hx⟩

theorem intervalCap_size (hR : 0 ≤ R) : (intervalCap R).real univ = 2*R := by
  rw [intervalCap,measureReal_restrict_apply_univ,Real.volume_real_Icc,
    max_eq_left (by linarith)]
  ring

theorem intervalPoly_integrable (R : ℝ) (p : Polynomial ℝ) :
    Integrable (fun x => p.eval x) (intervalCap R) :=
  p.continuous.continuousOn.integrableOn_compact isCompact_Icc

theorem countable_L1_polynomials (hR : 0 < R) :
    ∃ S : Set (Polynomial ℝ), S.Countable ∧
      ∀ (f : ℝ → ℝ), Integrable f (intervalCap R) → ∀ ε : ℝ, 0 < ε →
        ∃ p ∈ S, (∫ x, |p.eval x - f x| ∂intervalCap R) ≤ ε := by
  obtain ⟨S,hs,ha⟩ := countable_uniform_polynomials R
  refine ⟨S,hs,?_⟩
  intro f hf ε hε
  obtain ⟨g,_,hh,hg,ig⟩ := hf.exists_hasCompactSupport_integral_sub_le (show 0 < ε/2 by positivity)
  let δ := (ε/2)/(2*R)
  obtain ⟨p,hp,h⟩ := ha g hg δ (by unfold δ; positivity)
  refine ⟨p,hp,?_⟩
  have hi := intervalPoly_integrable R p
  calc
    _ ≤ ∫ x, δ + ‖f x - g x‖ ∂intervalCap R := by
      apply integral_mono_ae (hi.sub' hf).abs
        ((integrable_const δ).add (hf.sub' ig).norm)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      change |p.eval x - f x| ≤ δ + ‖f x - g x‖
      rw [Real.norm_eq_abs,abs_sub_comm (f x)]
      exact (abs_sub_le (p.eval x) (g x) (f x)).trans (add_le_add_left (h x hx).le _)
    _ ≤ _ := by
      rw [integral_add (integrable_const _) (hf.sub' ig).norm,
        integral_const,intervalCap_size hR.le,smul_eq_mul]
      dsimp only [δ]
      rw [mul_div_cancel₀ _ (mul_pos zero_lt_two hR).ne']
      linarith only [hh]

/-- Adjust only the constant coefficient, to obtain exactly a prescribed total mass. -/
def setMass (R M : ℝ) (p : Polynomial ℝ) :=
  p + Polynomial.C ((M - ∫ x, p.eval x ∂intervalCap R) / (2*R))

theorem setMass_integral (hR : 0 < R) (M : ℝ) (p : Polynomial ℝ) :
    (∫ x, (setMass R M p).eval x ∂intervalCap R) = M := by
  simp only [setMass,Polynomial.eval_add,Polynomial.eval_C]
  rw [integral_add (intervalPoly_integrable R p) (integrable_const _),integral_const,
    smul_eq_mul,intervalCap_size hR.le,mul_div_cancel₀ _ (mul_pos zero_lt_two hR).ne',
    add_sub_cancel]

theorem setMass_bound (hR : 0 < R) (M : ℝ) (p : Polynomial ℝ)
    {f : ℝ → ℝ} (hf : Integrable f (intervalCap R)) :
    (∫ x, |(setMass R M p).eval x - f x| ∂intervalCap R) ≤
      2 * (∫ x, |p.eval x - f x| ∂intervalCap R) +
      |M - ∫ x, f x ∂intervalCap R| := by
  let A := ∫ x, p.eval x ∂intervalCap R
  let B := ∫ x, f x ∂intervalCap R
  let c := (M - A)/(2*R)
  have hi := intervalPoly_integrable R p
  have hj := intervalPoly_integrable R (setMass R M p)
  have h₀ : |A - B| ≤ ∫ x, |p.eval x - f x| ∂intervalCap R := by
    unfold A B
    rw [← integral_sub hi hf]
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := intervalCap R) (fun x => p.eval x - f x)
  have h₁ : (∫ _x, |c| ∂intervalCap R) = |M-A| := by
    rw [integral_const,smul_eq_mul,intervalCap_size hR.le,abs_div,
      abs_of_pos (mul_pos zero_lt_two hR),mul_div_cancel₀ _ (mul_pos zero_lt_two hR).ne']
  calc
    _ ≤ ∫ x, |p.eval x - f x| + |c| ∂intervalCap R := by
      apply integral_mono (hj.sub' hf).abs ((hi.sub' hf).abs.add (integrable_const _))
      intro x
      change |(p + Polynomial.C c).eval x - f x| ≤ |p.eval x - f x| + |c|
      rw [Polynomial.eval_add,Polynomial.eval_C,add_sub_right_comm]
      exact abs_add_le _ _
    _ ≤ _ := by
      rw [integral_add (hi.sub' hf).abs (integrable_const _),h₁]
      have h₂ := abs_sub_le M B A
      rw [abs_sub_comm B A] at h₂
      change _ ≤ 2 * _ + |M-B|
      linarith only [h₀,h₂]

theorem countable_mass_polynomials (hR : 0 < R) (M : ℝ) :
    ∃ S : Set (Polynomial ℝ), S.Countable ∧
      (∀ p ∈ S, (∫ x, p.eval x ∂intervalCap R) = M) ∧
      ∀ (f : ℝ → ℝ), Integrable f (intervalCap R) → ∀ ε : ℝ, 0 < ε →
        ∃ p ∈ S, (∫ x, |p.eval x - f x| ∂intervalCap R) ≤
          2*ε + |M - ∫ x, f x ∂intervalCap R| := by
  obtain ⟨S,hs,h⟩ := countable_L1_polynomials hR
  refine ⟨setMass R M '' S,hs.image _,?_,?_⟩
  · rintro _ ⟨p,_,rfl⟩
    exact setMass_integral hR M p
  intro f hf ε hε
  obtain ⟨p,hp,h₀⟩ := h f hf ε hε
  exact ⟨_,mem_image_of_mem _ hp,(setMass_bound hR M p hf).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left h₀ zero_le_two) _)⟩

end Directions.Mantle
