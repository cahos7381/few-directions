module

public import Directions.Reduction.Mantle27Tangent

/-!
# Symmetric interaction energies and constrained first variations
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g lo hi v : Ω → ℝ} {K : Ω → Ω → ℝ}

/-- Uniform density bound relative to a reference measure. -/
structure Box (μ : Measure Ω) (f : Ω → ℝ) : Prop where
  measurable : Measurable f
  bound : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1

theorem Transfer.box {d : Ω → ℝ} (hd : Transfer μ lo hi d)
    (hl : ∀ᵐ x ∂μ, lo x ≤ 1) (hh : ∀ᵐ x ∂μ, hi x ≤ 1) : Box μ d := by
  refine ⟨hd.1, ?_⟩
  filter_upwards [hl,hh,hd.2.2.1] with x h₁ h₂ hx
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨(neg_le_neg h₁).trans hx.1,hx.2.trans h₂⟩

/-- The density of the quadratic pairing relative to the product reference measure. -/
def pair (K : Ω → Ω → ℝ) (f g : Ω → ℝ) (p : Ω × Ω) : ℝ :=
  K p.1 p.2 * g p.2 * f p.1

def interact (μ : Measure Ω) (K : Ω → Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  ∫ p, pair K f g p ∂μ.prod μ

def potential (μ : Measure Ω) (K : Ω → Ω → ℝ) (g : Ω → ℝ) (x : Ω) : ℝ :=
  ∫ y, K x y * g y ∂μ

def objective (μ : Measure Ω) (K : Ω → Ω → ℝ) (v f : Ω → ℝ) : ℝ :=
  interact μ K f f + ∫ x, v x * f x ∂μ

def marginal (μ : Measure Ω) (K : Ω → Ω → ℝ) (v f : Ω → ℝ) (x : Ω) : ℝ :=
  2 * potential μ K f x + v x

theorem integrable_weight (ik : Integrable (Function.uncurry K) (μ.prod μ))
    (hg : Box μ g) :
    Integrable (fun p : Ω × Ω => K p.1 p.2 * g p.2) (μ.prod μ) :=
  ik.mul_bdd (hg.measurable.comp measurable_snd).aestronglyMeasurable
    (Measure.quasiMeasurePreserving_snd.ae hg.bound)

theorem integrable_pair (ik : Integrable (Function.uncurry K) (μ.prod μ))
    (hf : Box μ f) (hg : Box μ g) :
    Integrable (pair K f g) (μ.prod μ) :=
  (integrable_weight ik hg).mul_bdd (hf.measurable.comp measurable_fst).aestronglyMeasurable
    (Measure.quasiMeasurePreserving_fst.ae hf.bound)

theorem interact_diagonal (ik : Integrable (Function.uncurry K) (μ.prod μ))
    (hf : Box μ f) (hg : Box μ g) (t : ℝ) :
    interact μ K (fun x => f x + t * g x) (fun x => f x + t * g x) =
    interact μ K f f + t * (interact μ K f g + interact μ K g f) + t^2 * interact μ K g g := by
  have h₀ : pair K (fun x => f x + t * g x) (fun x => f x + t * g x) =
      (fun p => pair K f f p + t * (pair K f g p + pair K g f p) + t^2 * pair K g g p) := by
    ext p
    dsimp [pair]
    ring
  have h₁ := integrable_pair ik hf hf
  have h₂ := integrable_pair ik hf hg
  have h₃ := integrable_pair ik hg hf
  have h₄ := integrable_pair ik hg hg
  have h₅ : Integrable (fun p => pair K f g p + pair K g f p) (μ.prod μ) := h₂.add h₃
  have h₆ : Integrable (fun p => pair K f f p + t * (pair K f g p + pair K g f p))
      (μ.prod μ) := h₁.add (h₅.const_mul t)
  simp only [interact,h₀]
  rw [integral_add h₆ (h₄.const_mul (t^2)),
    integral_add h₁ (h₅.const_mul t),integral_const_mul,integral_const_mul,
    integral_add h₂ h₃]

variable [SFinite μ]

theorem interact_comm (hs : ∀ x y, K x y = K y x) (f g : Ω → ℝ) :
    interact μ K f g = interact μ K g f := by
  unfold interact
  rw [← integral_prod_swap (pair K f g)]
  congr 1
  ext ⟨x,y⟩
  dsimp [pair]
  rw [hs y x,mul_right_comm]

theorem interact_eq_potential (ik : Integrable (Function.uncurry K) (μ.prod μ))
    (hf : Box μ f) (hg : Box μ g) :
    interact μ K f g = ∫ x, potential μ K g x * f x ∂μ := by
  unfold interact
  rw [integral_prod _ (integrable_pair ik hf hg)]
  simp only [pair,integral_mul_const,potential]

theorem integrable_potential (ik : Integrable (Function.uncurry K) (μ.prod μ))
    (hg : Box μ g) : Integrable (potential μ K g) μ :=
  (integrable_weight ik hg).integral_prod_left

theorem objective_diagonal (ik : Integrable (Function.uncurry K) (μ.prod μ))
    (hs : ∀ x y, K x y = K y x) (iv : Integrable v μ)
    (hf : Box μ f) (hg : Box μ g) (t : ℝ) :
    objective μ K v (fun x => f x + t * g x) =
    objective μ K v f + t * (∫ x, marginal μ K v f x * g x ∂μ) +
      t^2 * interact μ K g g := by
  have h₁ := iv.mul_bdd hf.measurable.aestronglyMeasurable hf.bound
  have h₂ := iv.mul_bdd hg.measurable.aestronglyMeasurable hg.bound
  have h₃ := (integrable_potential ik hf).mul_bdd hg.measurable.aestronglyMeasurable hg.bound
  have h₄ : (fun x => v x * (f x + t * g x)) =
      (fun x => v x * f x + t * (v x * g x)) := by
    ext x
    ring
  have h₅ : (fun x => marginal μ K v f x * g x) =
      (fun x => 2 * (potential μ K f x * g x) + v x * g x) := by
    ext x
    dsimp [marginal]
    ring
  unfold objective
  rw [interact_diagonal ik hf hg t,interact_comm hs f g,interact_eq_potential ik hg hf,
    h₄,h₅,integral_add h₁ (h₂.const_mul t),integral_add (h₃.const_mul 2) h₂,
    integral_const_mul,integral_const_mul]
  ring

theorem objective_stationary (ik : Integrable (Function.uncurry K) (μ.prod μ))
    (hs : ∀ x y, K x y = K y x) (iv : Integrable v μ)
    (hf : Box μ lo) (hhi : Box μ hi) (hl : 0 ≤ᵐ[μ] lo) (hh : 0 ≤ᵐ[μ] hi)
    (hmax : ∀ d : Ω → ℝ, Transfer μ lo hi d →
      objective μ K v (fun x => lo x + d x) ≤ objective μ K v lo) :
    Stationary μ lo hi (marginal μ K v lo) := by
  apply stationary_of_maximum hl hh hmax
  intro d hd
  have h₀ {r : Ω → ℝ} (hr : Box μ r) : ∀ᵐ x ∂μ, r x ≤ 1 := by
    filter_upwards [hr.bound] with x hx
    rw [Real.norm_eq_abs] at hx
    exact (le_abs_self _).trans hx
  exact ⟨interact μ K d d, fun t _ => objective_diagonal ik hs iv hf
    (hd.box (h₀ hf) (h₀ hhi)) t⟩

omit [SFinite μ] in
theorem Stationary.congr (hs : Stationary μ lo hi f) (h : f =ᵐ[μ] g) :
    Stationary μ lo hi g := by
  intro d hd id hb h₀
  have hu : (fun x => f x * d x) =ᵐ[μ] (fun x => g x * d x) := by
    filter_upwards [h] with x hx
    rw [hx]
  rw [← integral_congr_ae hu]
  exact hs d hd id hb h₀

end Directions.Mantle
