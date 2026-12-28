module

public import Directions.Reduction.BearingPairs

/-!
# The normalized analytic correction and its exact finite energy
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Bearing

open scoped Classical Topology Matrix
open Wiring Jet Plex Frost Fekete Filter MeasureTheory
variable {v x y z u d : ℂ} {P A S : Finset ℂ} {l n : ℕ}
open BandGap
variable {μ ν ρ Λ : Measure ℂ} {Q R H S' : ℕ → Finset ℂ} {t : ℕ → ℂ}
  {C α B T R₀ : ℝ} {σ ψ : ℂ → ℂ} {ω : ℕ → ℂ → ℂ}

open Spire

def charge (A : Finset ℂ) (σ : ℂ → ℂ) (v : ℂ) :=
  ∏ d ∈ slopeSet A, form v (wrap d) ^ (links A σ d).card

def phase (A : Finset ℂ) (σ : ℂ → ℂ) :=
  ∏ d ∈ slopeSet A, ((conj (axis d))⁻¹) ^ (links A σ d).card

theorem charge_ne (hv : v.im≠0) (A : Finset ℂ) (σ : ℂ → ℂ) :
    charge A σ v ≠ 0 :=
  prod_ne_zero_iff.mpr fun d _ => pow_ne_zero _ (form_ne hv (wrap_norm d))

theorem charge_eq (A : Finset ℂ) (σ : ℂ → ℂ) (v : ℂ) :
    charge A σ v = phase A σ *
      Spire.correction (slopeSet A) (fun d => (links A σ d).card) v := by
  rw [phase,Spire.correction,←prod_mul_distrib]
  refine prod_congr rfl fun d _ => ?_
  rw [form_wrap,div_eq_mul_inv,mul_comm,mul_pow]

theorem charge_log (hv : v.im≠0) (A : Finset ℂ) (σ : ℂ → ℂ) :
    Real.log ‖charge A σ v‖ =
      ∑ d∈slopeSet A, ((links A σ d).card:ℝ) * kernel v (wrap d) := by
  rw [charge,norm_prod,Real.log_prod (fun d _ =>
    norm_ne_zero_iff.mpr (pow_ne_zero _ (form_ne hv (wrap_norm d))))]
  exact sum_congr rfl fun d _ => by rw [norm_pow,Real.log_pow,kernel]

theorem charge_pairs (hp : Regular (A∪S)) (ha : Disjoint A S)
    (hv : v.im≠0) (n : ℕ) :
    Real.log ‖charge (A∪S) (Spire.signs A) v‖ / (n:ℝ)^2 =
      ((pairEnergy n A A v - pairEnergy n A A I) +
       (pairEnergy n S S v - pairEnergy n S S I)) / 2 := by
  rw [charge_log hv,←pair_log (Spire.subset_regular hp subset_union_left) hv,
    ←pair_log (Spire.subset_regular hp subset_union_right) hv]
  have he := jamison_signed_measure hp ha (fun d => kernel v (wrap d))
  rw [← add_div,← he]
  ring

theorem normalized_transform {D : Finset ℂ} (hp : Regular P) (hd : D ⊆ P) (ha : A ⊆ D)
    (hf : DifferentiableOn ℂ ψ (Metric.ball 0 R₀))
    (hs : B*T+B < R₀) (hb : ∀ x∈A, ‖x‖≤B) (σ : ℂ → ℂ)
    (Z : Matrix (Fin l) (Fin l) ℂ) :
    ∃ G : ℂ → ℂ, (∀ t : ℂ, ‖t‖ ≤ T → AnalyticAt ℂ G t) ∧ ∀ z : ℂ, z.im ≠ 0 →
      G z = charge A σ z * (hankelOn A z (signed P D A σ ψ z) l + Z).det := by
  obtain ⟨G,hG,he⟩ := signed_transform hp hd ha hf hs hb σ Z
  refine ⟨fun z => phase A σ * G z,fun t ht => analyticAt_const.mul (hG t ht),?_⟩
  intro z hz
  simp only [he z hz,charge_eq,mul_assoc]

end Bearing

end Directions
