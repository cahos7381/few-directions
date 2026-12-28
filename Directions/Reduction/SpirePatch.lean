module

public import Directions.Reduction.SpireRank
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Patching local holomorphic formulas through a finite slope set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Spire

open scoped Classical Matrix
open Wiring Jet Polynomial Plex
variable {P A : Finset ℂ} {x y t z : ℂ} {d : ℝ} {l k : ℕ} {σ ψ : ℂ → ℂ}

open Filter
open scoped Topology
variable {D : Finset ℝ}

def away (D : Finset ℝ) (z : ℂ) : Prop :=
  ∀ d ∈ D, z ≠ (d:ℂ)

theorem nonreal (ht : t.im ≠ 0) (D : Finset ℝ) : away D t :=
  fun _ _ he => ht (by rw [he, ofReal_im])

theorem isolated (D : Finset ℝ) (t : ℂ) :
    ∀ᶠ w in 𝓝 t, w = t ∨ away D w := by
  have h : ∀ᶠ w in 𝓝 t, ∀ d ∈ D, w = (d:ℂ) → w = t := by
    rw [Finset.eventually_all]
    intro d _
    by_cases he : t = (d:ℂ)
    · exact Eventually.of_forall fun w hw => hw.trans he.symm
    have hs : ∀ᶠ w in 𝓝 t, w ≠ (d:ℂ) := continuousAt_id.eventually_ne he
    exact hs.mono fun _ hw he => (hw he).elim
  filter_upwards [h] with w hw
  by_cases he : w = t
  · exact Or.inl he
  exact Or.inr fun d hd hh => he (hw d hd hh)

theorem patch {f : ℂ → ℂ}
    (h : ∀ t : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g t ∧ ∀ z, away D z → g z = f z) :
    ∃ G : ℂ → ℂ, (∀ t, AnalyticAt ℂ G t) ∧ ∀ z, away D z → G z = f z := by
  choose g hg he using h
  refine ⟨fun t => g t t,?_,fun z hz => he z z hz⟩
  intro t
  apply (hg t).congr
  filter_upwards [isolated D t] with z hz
  rcases hz with rfl|ha
  · rfl
  exact (he t z ha).trans (he z z ha).symm

def denominator (D : Finset ℝ) (z : ℂ) := ∏ d ∈ D, (z-(d:ℂ))

def correction (D : Finset ℝ) (r : ℝ → ℕ) (z : ℂ) := ∏ d ∈ D, (z-(d:ℂ))^(r d)

theorem denom_ne (hz : away D z) : denominator D z ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hd => sub_ne_zero.mpr (hz _ hd)

theorem denom_at (hd : d ∈ D) (z : ℂ) :
    denominator D z = (z-d)*denominator (D.erase d) z :=
  (mul_prod_erase D (fun a => z-(a:ℂ)) hd).symm

theorem correct_at (hd : d ∈ D) (r : ℝ → ℕ) (z : ℂ) :
    correction D r z = (z-d)^(r d)*correction (D.erase d) r z :=
  (mul_prod_erase D (fun a => (z-(a:ℂ))^(r a)) hd).symm

theorem reduced_ne (D : Finset ℝ) (d : ℝ) : denominator (D.erase d) d ≠ 0 := by
  apply denom_ne
  exact fun a ha he => (mem_erase.mp ha).1 (ofReal_injective he.symm)

theorem analytic_denom (D : Finset ℝ) (t : ℂ) : AnalyticAt ℂ (denominator D) t := by
  unfold denominator
  exact Finset.analyticAt_fun_prod D fun _ _ => analyticAt_id.sub analyticAt_const

theorem analytic_correct (D : Finset ℝ) (r : ℝ → ℕ) (t : ℂ) :
    AnalyticAt ℂ (correction D r) t := by
  unfold correction
  exact Finset.analyticAt_fun_prod D fun d _ => (analyticAt_id.sub analyticAt_const).pow (r d)

end Spire

end Directions
