module

public import Directions.Rigidity.Mantle27Proxy

/-!
# Pointwise symmetric means imply a tested estimate with no limit interchange
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
  {u v : Ω → ℝ} {F φ : ℝ → ℝ} {K : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

open Metric
variable {U E : Set ℝ} {D : ℝ → ℝ → ℝ} {t q ε a b x : ℝ}

/-- The actual pair of normalized boundary increments. The trace F and the
height loss D are both divided by π. -/
def normalPair (μ : Measure ℝ) (F : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (x t a b : ℝ) :=
  (F (x+t*a) + F (x+t*(-a)) - 2*F x)/t +
    b * (slopeMean μ (x+t*a) (t*b) + slopeMean μ (x+t*(-a)) (t*b) -
      D (x+t*a) (t*b) - D (x+t*(-a)) (t*b))

structure BoundaryMean (ρ : Measure Ω) (u v : Ω → ℝ) (μ : Measure ℝ)
    (F : ℝ → ℝ) (U : Set ℝ) (D : ℝ → ℝ → ℝ) : Prop where
  error : ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ e t ∧ ∀ x : ℝ, ∀ h ∈ Ioc (0:ℝ) t, -e t ≤ D x h
  mean : ∀ s ∈ U, ∀ R : ℝ, 0 < R → closedBall s R ⊆ U →
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᵐ x : ℝ, x ∈ closedBall s R →
      Integrable (fun w => normalPair μ F D x t (u w) (v w)) ρ ∧
      0 ≤ ∫ w, normalPair μ F D x t (u w) (v w) ∂ρ

theorem level_pointwise
    (ht : 0 < t) (hb : 0 < b ∧ b ≤ 1) (he : 0 ≤ ε)
    (hl : ∀ x : ℝ, ∀ h ∈ Ioc (0:ℝ) t, -ε ≤ D x h)
    (hd : ∀ x ∈ E, ∀ h ∈ Ioc (0:ℝ) t, q ≤ D x h) (x : ℝ) :
    q * (E.indicator (fun _ => 1) x) * b ≤ b * D x (t*b) + ε := by
  have htb : t*b ∈ Ioc 0 t :=
    ⟨mul_pos ht hb.1,mul_le_of_le_one_right ht.le hb.2⟩
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx,mul_one,mul_comm q]
    exact (mul_le_mul_of_nonneg_left (hd x hx _ htb) hb.1.le).trans (le_add_of_nonneg_right he)
  rw [indicator_of_notMem hx,mul_zero,zero_mul]
  linarith only [mul_le_mul_of_nonneg_left (hl x _ htb) hb.1.le,
    mul_le_of_le_one_left he hb.2]

omit [MeasurableSpace Ω] [IsFiniteMeasure μ] in
theorem proxy_upper (μ : Measure ℝ) (u v : Ω → ℝ) (F : ℝ → ℝ)
    (hf : FlatTest φ K) (ht : 0 < t) (he : 0 ≤ ε)
    (hl : ∀ x : ℝ, ∀ h ∈ Ioc (0:ℝ) t, -ε ≤ D x h)
    (hd : ∀ x ∈ E, ∀ h ∈ Ioc (0:ℝ) t, q ≤ D x h)
    (w : Ω) (hb : 0 < v w ∧ v w ≤ 1) (x : ℝ) :
    φ x * normalPair μ F D x t (u w) (v w) ≤ proxy u v μ F φ E q t ε (w,x) := by
  have h₁ := level_pointwise ht hb he hl hd (x+t*u w)
  have h₂ := level_pointwise ht hb he hl hd (x+t*(-u w))
  have h : 0 ≤ φ x * ((v w*D (x+t*u w) (t*v w) + ε -
      q * (E.indicator (fun _ => 1) (x+t*u w)) * v w) +
      (v w*D (x+t*(-u w)) (t*v w) + ε -
      q * (E.indicator (fun _ => 1) (x+t*(-u w))) * v w)) :=
    mul_nonneg (hf.nonneg x) (add_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂))
  unfold normalPair proxy movedMean movedMass movedTrace travel
  dsimp only
  rw [← sub_nonneg]
  convert h using 1
  ring

end Directions.Mantle
