module

public import Directions.Rigidity.Mantle27Drop

/-!
# The mixed limit of the angular form with one varying density
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {A D f w : X → ℝ} {b M L : ℝ} {z e v : ℕ → X → ℝ}
  {K : X → X → ℝ} {J Q : ℕ → X → X → ℝ} {c r : ℕ → ℝ}
  {B : (X → ℝ) → (X → ℝ) → ℝ}

/-- The second density is fixed. No convergence of the quadratic form on two
varying weakly convergent inputs is assumed. -/
def CrossTests (μ : Measure X) (Q : ℕ → X → X → ℝ)
    (B : (X → ℝ) → (X → ℝ) → ℝ) : Prop :=
  ∀ (k : ℕ → ℕ), StrictMono k → ∀ (z : ℕ → X → ℝ) (f g : X → ℝ),
    (∀ n, Fraction μ (z n)) → Fraction μ f → Fraction μ g → WeakTests μ z f →
    Tendsto (fun n => interact μ (Q (k n)) (z n) g) atTop (𝓝 (B f g))

omit [IsFiniteMeasure μ] in
theorem field_vanish (he : ∀ n, Integrable (e n) μ)
    (ht : Tendsto (fun n => ∫ x, ‖e n x‖ ∂μ) atTop (𝓝 0))
    (hz : ∀ n, Box μ (z n)) :
    Tendsto (fun n => ∫ x, e n x*z n x ∂μ) atTop (𝓝 0) := by
  apply squeeze_zero_norm _ ht
  intro n
  apply norm_integral_le_of_norm_le (he n).norm
  filter_upwards [(hz n).bound] with x hx
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hx

omit [IsFiniteMeasure μ] in
theorem CrossTests.tangent (hB : CrossTests μ Q B)
    (ha : Fraction μ A) (hd : Fraction μ D)
    (he : ∀ n, Integrable (e n) μ)
    (ht : Tendsto (fun n => ∫ x, ‖e n x‖ ∂μ) atTop (𝓝 0))
    {k : ℕ → ℕ} (hk : StrictMono k)
    (hz : ∀ n, Fraction μ (z n)) (hf : Fraction μ f) (hw : WeakTests μ z f) :
    Tendsto (fun n => -tangentAt μ (Q (k n)) A D (e (k n)) f (z n)) atTop
      (𝓝 (B f D+B f A-B f f)) := by
  have h₀ : WeakTests μ (fun _ => f) f := fun _ _ => tendsto_const_nhds
  have h₁ := (hB k hk z f f hz hf hf hw).const_mul 2
  have h₂ := hB k hk (fun _ => f) f f (fun _ => hf) hf hf h₀
  have h₃ := hB k hk z f A hz hf ha hw
  have h₄ := hB k hk z f D hz hf hd hw
  have h₅ := field_vanish (z := z) (e := e ∘ k) (fun _ => he _) (ht.comp hk.tendsto_atTop)
    (fun _ => (hz _).box)
  have hl := ((((h₁.sub h₂).sub h₃).sub h₄).add h₅).neg
  rw [show -(2*B f f - B f f - B f A - B f D + 0) = B f D+B f A-B f f by ring] at hl
  exact hl

/-- c is the height times π. The allowed error r is a bound on the normalized
loss, not a bound on the unscaled objectives. -/
structure NearHeights (μ : Measure X) (A D : X → ℝ) (b : ℝ)
    (K : X → X → ℝ) (w : X → ℝ) (M : ℝ)
    (J Q : ℕ → X → X → ℝ) (v e : ℕ → X → ℝ) (c r : ℕ → ℝ)
    (z : ℕ → X → ℝ) (L : ℝ) : Prop where
  base : Surface μ K A D w
  bound : ∀ f, Capped μ A b f → heightAt μ K A D w f ≤ M
  shift : ∀ n, HeightShift μ K (J n) (Q n) w (v n) (e n) (c n)
  positive : ∀ n, 0 < c n
  small : Tendsto c atTop (𝓝 0)
  symmetric : ∀ n x y, J n x y = J n y x
  concave : ∀ n, CondNegative μ (J n)
  kernel : ∀ n, ∀ᵐ p ∂μ.prod μ, 0 ≤ Q n p.1 p.2
  field : Tendsto (fun n => ∫ x, ‖e n x‖ ∂μ) atTop (𝓝 0)
  feasible : ∀ n, Capped μ A b (z n)
  loss : ∀ n, (M - heightAt μ (J n) A D (v n) (z n))/c n ≤ r n
  limit : Tendsto r atTop (𝓝 L)

end Directions.Mantle
