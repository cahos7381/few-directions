module

public import Directions.Rigidity.Mantle27RayGrowth

/-!
# Automatic logarithmic growth of the charged extremum
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Plex Real Metric
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {χ : Measure ℝ} [IsFiniteMeasure χ]
  {s h B K x t : ℝ} {p q z : ℂ} {A D : ℂ → ℝ} {b : ℝ} {F : ℂ → ℂ} {r : ℕ → ℂ → ℝ}

variable {U : Set ℂ}

theorem field_compact_growth (hf : Continuous F) (B : ℝ) (hu : IsCompact U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ U, |z.re| ≤ K ∧ ∀ p : ℂ, ‖p‖ ≤ B →
      ‖externalAt F (liftZ z.re |z.im|) p - externalAt F Complex.I p‖ ≤ (1+K)*light z := by
  have hc : Continuous (fun w : ℂ × ℂ =>
      externalAt F (liftZ w.1.re |w.1.im|) w.2 - externalAt F Complex.I w.2) := by
    unfold externalAt project liftZ
    fun_prop
  obtain ⟨C,hC⟩ := (hu.prod (isCompact_closedBall (0:ℂ) B)).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨D,hD⟩ := hu.exists_bound_of_continuousOn Complex.continuous_re.continuousOn
  let K := max 0 (max D C)
  have hk : 0 ≤ K := le_max_left _ _
  refine ⟨K,hk,fun z hz => ⟨?_,?_⟩⟩
  · rw [← Real.norm_eq_abs]
    exact (hD _ hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  intro p hp
  have hh := hC (z,p) ⟨hz,by simpa using hp⟩
  have hm : C ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  exact hh.trans ((hm.trans (le_add_of_nonneg_left zero_le_one)).trans
    (le_mul_of_one_le_right (add_nonneg zero_le_one hk) (light_one z)))

theorem Landscape.growth (hl : Landscape μ A D b B F r) (hz : z.im ≠ 0)
    (hk : |z.re| ≤ K) (he : ∀ p : ℂ, ‖p‖ ≤ B →
      ‖externalAt F (liftZ z.re |z.im|) p - externalAt F Complex.I p‖ ≤ (1+K)*light z) :
    |bestChart μ A D b F (liftZ z.re |z.im|)| ≤
      ((1+K)*variationMass μ + |landscapeValue μ A D F r Complex.I|)*light z := by
  have hn := liftZ_nonreal z.re (abs_pos.mpr hz)
  have hi : Complex.I.im ≠ 0 := by simp
  have hh := hl.stable hi hn (fun p q => logDistance_light p q hz hk) he
  rw [← hl.away_eq hn,add_mul,mul_right_comm _ (variationMass μ)]
  rw [Real.norm_eq_abs] at hh
  apply (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hh)).trans
  exact add_le_add le_rfl (le_mul_of_one_le_right (abs_nonneg _) (light_one z))

theorem charged_compact_growth (hp : PointLaw μ B) (ha : Fraction μ A) (hd : Fraction μ D)
    (hb : ∃ f, Capped μ A b f) (hf : Continuous F)
    (χ : Measure ℝ) [IsFiniteMeasure χ] (hu : IsCompact U) :
    ∃ C : ℝ, ∀ z ∈ U, z.im ≠ 0 → |chargedValue μ A D b F χ z| ≤ C * light z := by
  obtain ⟨r,hr⟩ := denseMask_exists hb
  have hl : Landscape μ A D b B F r := ⟨hp,ha,hd,hf,hr⟩
  obtain ⟨K,_,hk⟩ := field_compact_growth hf B hu
  let M := (1+K)*variationMass μ + |landscapeValue μ A D F r Complex.I|
  refine ⟨(M + (1+K)*χ.real univ)/π,?_⟩
  intro z hz hn
  obtain ⟨h₁,h₂⟩ := hk _ hz
  have hs := hl.growth hn h₁ h₂
  have ht := rayPotential_light χ hn h₁
  rw [chargedValue,heightValue,abs_div,abs_of_pos pi_pos,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ pi_pos.le
  apply (abs_add_le _ _).trans
  rw [add_mul,mul_right_comm _ (χ.real univ)]
  exact add_le_add hs ht

theorem charged_growth (hp : PointLaw μ B) (ha : Fraction μ A) (hd : Fraction μ D)
    (hb : ∃ f, Capped μ A b f) (hf : Continuous F)
    (χ : Measure ℝ) [IsFiniteMeasure χ] (x t : ℝ) :
    ∃ C : ℝ, ∀ z ∈ sphere (x:ℂ) t, z.im ≠ 0 → |chargedValue μ A D b F χ z| ≤ C * light z :=
  charged_compact_growth hp ha hd hb hf χ (isCompact_sphere _ _)

end Directions.Mantle
