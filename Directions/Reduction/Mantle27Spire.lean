module

public import Directions.Reduction.SpireTransform

/-!
# Local holomorphic correction of signed Hankel moments
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Wiring Jet Polynomial Plex Spire
open scoped Matrix ComplexConjugate

variable {P D A : Finset ℂ} {x t : ℂ} {d : ℝ} {l : ℕ} {ψ : ℂ → ℂ}

/-- Pointwise patching needs no globally holomorphic numerator. The same patched
function works at every point where the numerator happens to be holomorphic. -/
theorem local_quotient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ℂ → Matrix ι ι ℂ} {S : Finset ℝ} {r : ℝ → ℕ}
    (hr : ∀ d ∈ S, (H d).rank ≤ r d) :
    ∃ G : ℂ → ℂ, (∀ z, hol H z → AnalyticAt ℂ G z) ∧
      ∀ z, away S z → G z = correction S r z * ((denominator S z)⁻¹ • H z).det := by
  have hap (t : ℂ) : ∃ g : ℂ → ℂ, (hol H t → AnalyticAt ℂ g t) ∧
      ∀ z, away S z → g z = raw H S r z := by
    by_cases ht : away S t
    · exact ⟨raw H S r,fun ha => analytic_raw ha ht r,fun _ _ => rfl⟩
    unfold away at ht
    push Not at ht
    obtain ⟨d,hd,rfl⟩ := ht
    exact ⟨localForm H S r d,fun ha => analytic_local ha S r,
      fun _ hz => local_eq hd (hr d hd) hz⟩
  choose g hg he using hap
  refine ⟨fun z => g z z,?_,?_⟩
  · intro t ht
    apply (hg t ht).congr
    filter_upwards [isolated S t] with z hz
    rcases hz with rfl|ha
    · rfl
    exact (he t z ha).trans (he z z ha).symm
  · intro z hz
    dsimp only
    rw [he z z hz,raw,Matrix.det_smul,inv_pow]
    ring

/-- The multiplier may depend jointly on the slope and on the projected node,
provided that it agrees across coincident nodes at each pole. -/
def coupled (D A : Finset ℂ) (l : ℕ) (σ : ℂ → ℂ) (Ψ : ℂ → ℂ → ℂ) (t : ℂ) :=
  projected D A l σ (Ψ t) t

theorem analytic_coupled (D A : Finset ℂ) (σ : ℂ → ℂ) {Ψ : ℂ → ℂ → ℂ}
    (hΨ : ∀ x ∈ A, AnalyticAt ℂ (fun z => Ψ z (project z x)) t)
    (Z : Matrix (Fin l) (Fin l) ℂ) :
    hol (fun z => Spire.numerator D A σ (Ψ z) Z z) t := by
  intro i j
  simp only [Spire.numerator,principalPart,Matrix.add_apply,Matrix.of_apply,Matrix.smul_apply,
    smul_eq_mul,Spire.node]
  apply AnalyticAt.fun_add
  · apply Finset.analyticAt_fun_sum
    intro x hx
    exact analyticAt_const.mul ((((analytic_plug (Jet.weight D x) t).mul
      (analytic_plug (Jet.weight A x) t)).mul (hΨ x hx)).mul ((analytic_project x t).pow _))
  exact (analytic_denom _ _).mul analyticAt_const

theorem coupled_transform (hd : Regular D) (ha : A ⊆ D)
    (σ : ℂ → ℂ) (Ψ : ℂ → ℂ → ℂ) (Z : Matrix (Fin l) (Fin l) ℂ) :
    ∃ G : ℂ → ℂ, (∀ t, (∀ x ∈ A, AnalyticAt ℂ (fun z => Ψ z (project z x)) t) →
        AnalyticAt ℂ G t) ∧ ∀ z : ℂ, z.im ≠ 0 →
      G z = correction (slopeSet A) (fun d => (links A σ d).card) z *
        (coupled D A l σ Ψ z + Z).det := by
  obtain ⟨G,hG,he⟩ := local_quotient
    (H := fun z => Spire.numerator D A σ (Ψ z) Z z) (r := fun d => (links A σ d).card)
    (S := slopeSet A) (fun d h => num_rank hd ha h σ (Ψ d) Z)
  refine ⟨G,fun _ h => hG _ (analytic_coupled D A σ h Z),?_⟩
  intro z hz
  have hs := nonreal hz (slopeSet A)
  rw [he _ hs,Spire.numerator,smul_add,inv_smul_smul₀ (denom_ne hs),projected_eq hd ha hz,coupled]

end Directions.Mantle
