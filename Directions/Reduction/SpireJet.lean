module

public import Directions.Reduction.SpirePatch
public import Directions.Reduction.MaxVolPole

/-!
# Analytic divided differences for the entries and minors of a matrix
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

open MaxVol
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ℂ → Matrix ι ι ℂ}
  {D : Finset ℝ} {r : ℝ → ℕ}

def hol (H : ℂ → Matrix ι ι ℂ) (z : ℂ) :=
  ∀ i j, AnalyticAt ℂ (fun w => H w i j) z

theorem analytic_det (ha : hol H z) : AnalyticAt ℂ (fun w => (H w).det) z := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.fun_mul analyticAt_const
  exact Finset.analyticAt_fun_prod _ fun i _ => ha (σ i) i

omit [Fintype ι] in
theorem analytic_mix (A : Matrix ι ι ℂ) (S : Finset ι) (ha : hol H z) :
    hol (fun w => mix A (H w) S) z := by
  intro i j
  by_cases hi : i ∈ S
  · have h (w : ℂ) : mix A (H w) S i j = A i j :=
      congrFun (mix_in A (H w) hi) j
    simp only [h]
    exact analyticAt_const
  have h (w : ℂ) : mix A (H w) S i j = H w i j :=
    congrFun (mix_out A (H w) hi) j
  simp only [h]
  exact ha i j

def divided (H : ℂ → Matrix ι ι ℂ) (t z : ℂ) :=
  Matrix.of fun i j => dslope (fun w => H w i j) t z

omit [Fintype ι] [DecidableEq ι] in
theorem analytic_divided (ha : hol H z) (t : ℂ) : hol (divided H t) z :=
  fun i j => (ha i j).dslope t

omit [Fintype ι] [DecidableEq ι] in
theorem divided_eq (H : ℂ → Matrix ι ι ℂ) (t z : ℂ) :
    (z-t) • divided H t z = H z - H t := by
  ext i j
  exact sub_smul_dslope (fun w => H w i j) t z

def cut (H : ℂ → Matrix ι ι ℂ) (k : ℕ) (t z : ℂ) :=
  regularized (H t) (divided H t z) k (z-t)

theorem analytic_cut (ha : hol H z) (k : ℕ) (t : ℂ) :
    AnalyticAt ℂ (cut H k t) z := by
  unfold cut regularized
  apply Finset.analyticAt_fun_sum
  intro S _
  apply AnalyticAt.fun_mul
  · exact (analyticAt_id.sub analyticAt_const).pow _
  exact analytic_det (analytic_mix _ _ (analytic_divided ha t))

end Spire

end Directions
