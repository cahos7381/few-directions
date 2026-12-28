module

public import Directions.Rigidity.SailSides

/-!
# Reflection of the analytic field and the variational supremum
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sail

open Filter MeasureTheory Set Mantle Plex Frost BandGap Orchard
open scoped Classical Topology
variable {μ ν ρ Λ : Measure ℂ} {σ : Measure ℝ} {S T U : Set ℂ}
  {Q H R L J : ℕ → Finset ℂ} {C α B b E M K W : ℝ} {v z x y : ℂ}
  {P D A : Finset ℂ} {a f g : ℂ → ℝ} {F : ℂ → ℂ} {l r φ : ℕ → ℕ}
  {ω : ℕ → ℂ → ℂ}


variable {N : ℝ} {p : Polynomial ℝ}

theorem projected_norm (hx : ‖x‖≤B) (hv : ‖v‖≤K) :
    ‖project v x‖ ≤ B*K+B := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul ((abs_re_le_norm x).trans hx) hv (norm_nonneg _)
    ((norm_nonneg _).trans hx)) ((abs_im_le_norm x).trans hx)

theorem reflected (v x : ℂ) : project (conj v) x = conj (project v x) := by
  simp [project]

theorem reflected_kernel (v : ℂ) :
    logDistance (project (conj v)) = logDistance (project v) := by
  funext x y
  rw [logDistance,logDistance,reflected,reflected,← map_sub,norm_conj]

theorem reflected_score (hp : PointLaw μ B) (hf : FieldVersion F W N p)
    (hw : B*K+B<W) (hv : ‖v‖≤K) (a f g : ℂ → ℝ) :
    projectedScore μ a g F (conj v) f = projectedScore μ a g F v f := by
  rw [projectedScore,projectedScore,reflected_kernel,heightAt,heightAt]
  congr 1
  apply integral_congr_ae
  filter_upwards [hp.bounded] with x hx
  rw [externalAt,externalAt,reflected,hf.real _ ((projected_norm hx hv).trans_lt hw),conj_re]

theorem reflected_best (hp : PointLaw μ B) (hf : FieldVersion F W N p)
    (hw : B*K+B<W) (hv : ‖v‖≤K) (a g : ℂ → ℝ) (b : ℝ) :
    bestChart μ a g b F (liftZ v.re |v.im|) = bestChart μ a g b F v := by
  rcases le_total 0 v.im with hh|hh
  · rw [abs_of_nonneg hh,show liftZ v.re v.im = v from Complex.re_add_im v]
  have he : liftZ v.re |v.im| = conj v := by
    rw [abs_of_nonpos hh]
    apply Complex.ext <;> simp [liftZ]
  rw [he]
  have ht : projectedScore μ a g F (conj v) = projectedScore μ a g F v :=
    funext (reflected_score hp hf hw hv a · g)
  change sSup (projectedScore μ a g F (conj v) '' {f | Capped μ a b f}) = _
  rw [ht]
  rfl

open Trace.SampleScreen

variable [IsFiniteMeasure μ]

theorem charged (hp : PointLaw μ B) (h : ArcLimit Q Λ) (hn : ∀ᵐ d ∂Λ,d≠-1)
    (hs : MeasurableSet S) (ht : MeasurableSet T) (hb : 0≤b)
    (hf : FieldVersion F W N p) (hw : B*K+B<W) (hk : ‖v‖≤K) (hv : v.im≠0)
    (a g : ℂ → ℝ) :
    (Orchard.exponent μ Λ a g b F v + Bearing.compensation (μ.restrict S) (μ.restrict T) v) / Real.pi =
      chargedValue μ a g b F (pencilCharge μ (chartLaw Λ) b S T) v := by
  rw [chargedValue,heightValue,reflected_best hp hf hw hk,
    all_rays hp h hn hv hs ht hb,Orchard.exponent]
  ring

end Sail

end Directions
