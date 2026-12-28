module

public import Directions.Rigidity.Mantle27Strong

/-!
# Fixed-mass subdensities of an arbitrary mask
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {A D f g w : X → ℝ} {b : ℝ} {z : ℕ → X → ℝ}
  {K J Q : X → X → ℝ}

structure Capped (μ : Measure X) (A : X → ℝ) (b : ℝ) (f : X → ℝ) : Prop where
  fraction : Fraction μ f
  cap : f ≤ᵐ[μ] A
  mass : (∫ x, f x ∂μ) = b

omit [IsFiniteMeasure μ] in
theorem Fraction.diff (hf : Fraction μ f) (hg : Fraction μ g) :
    Box μ (fun x => g x-f x) := by
  refine ⟨hg.measurable.sub hf.measurable,?_⟩
  filter_upwards [hf.valid,hg.valid] with x hx hy
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem Capped.segment (hf : Capped μ A b f) (hg : Capped μ A b g)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Capped μ A b (fun x => f x+t*(g x-f x)) := by
  have h₁ := hf.fraction
  have h₂ := hg.fraction
  refine ⟨⟨h₁.measurable.add (measurable_const.mul (h₂.measurable.sub h₁.measurable)),
    ?_⟩,?_,?_⟩
  · filter_upwards [h₁.valid,h₂.valid] with x hx hy
    constructor <;> nlinarith only [hx.1,hx.2,hy.1,hy.2,ht.1,ht.2]
  · filter_upwards [hf.cap,hg.cap] with x hx hy
    nlinarith only [hx,hy,ht.1,ht.2]
  rw [integral_add h₁.integrable ((h₂.integrable.sub' h₁.integrable).const_mul t),
    integral_const_mul,integral_sub h₂.integrable h₁.integrable,hg.mass,hf.mass]
  ring

theorem WeakTests.mass (hw : WeakTests μ z f) :
    Tendsto (fun n => ∫ x, z n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  simpa only [one_mul] using hw (fun _ => 1) (integrable_const _)

theorem WeakTests.le (hw : WeakTests μ z f) (hz : ∀ n, Fraction μ (z n))
    (hf : Fraction μ f) (ha : Fraction μ A) (h : ∀ n, z n ≤ᵐ[μ] A) : f ≤ᵐ[μ] A := by
  let S := {x | A x < f x}
  have hs : MeasurableSet S := measurableSet_lt ha.measurable hf.measurable
  let u := S.indicator (fun _ => (1:ℝ))
  have hm : Integrable u μ := (integrable_const _).indicator hs
  have h₀ : ∀ᵐ x ∂μ, 0 ≤ u x := ae_of_all _ fun x => by
    by_cases hx : x ∈ S <;> simp [u,hx]
  have h₁ : (∫ x, u x*f x ∂μ) ≤ ∫ x, u x*A x ∂μ := by
    apply le_of_tendsto (hw u hm)
    refine Eventually.of_forall fun n =>
      integral_mono_ae ((hz n).box.integrable_prod hm) (ha.box.integrable_prod hm) ?_
    filter_upwards [h₀,h n] with x hx hy
    exact mul_le_mul_of_nonneg_left hy hx
  have h₂ : 0 ≤ᵐ[μ] (fun x => u x*f x - u x*A x) := by
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ S
    · have : A x < f x := hx
      simp [u,hx,this.le]
    simp [u,hx]
  have hi := (hf.box.integrable_prod hm).sub' (ha.box.integrable_prod hm)
  have he := (integral_eq_zero_iff_of_nonneg_ae h₂ hi).mp
    (le_antisymm (by rw [integral_sub (hf.box.integrable_prod hm)
      (ha.box.integrable_prod hm)]; exact sub_nonpos.mpr h₁)
      (integral_nonneg_of_ae h₂))
  filter_upwards [he] with x hx
  by_contra! hbad
  have hmem : x ∈ S := hbad
  simp only [u,indicator_of_mem hmem,one_mul,Pi.zero_apply] at hx
  exact hbad.ne' (sub_eq_zero.mp hx)

theorem Capped.weak_compact [IsSeparable μ] (ha : Fraction μ A)
    (hz : ∀ n, Capped μ A b (z n)) :
    ∃ (k : ℕ → ℕ) (f : X → ℝ), StrictMono k ∧ Capped μ A b f ∧ WeakTests μ (z ∘ k) f := by
  obtain ⟨k,f,hk,hf,hw⟩ := Fraction.weak_compact (fun n => (hz n).fraction)
  refine ⟨k,f,hk,⟨hf,hw.le (fun _ => (hz _).fraction) hf ha (fun _ => (hz _).cap),
    tendsto_nhds_unique hw.mass (tendsto_const_nhds.congr'
      (Eventually.of_forall fun _ => (hz _).mass.symm))⟩,hw⟩

end Directions.Mantle
