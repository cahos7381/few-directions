module

public import Directions.Reduction.SpireJet

/-!
# A holomorphic matrix with small rank at a node has a determinantal zero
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

theorem cut_eq (hr : (H t).rank ≤ k) (hne : z ≠ t) :
    (z-t)^k*(H z).det = (z-t)^Fintype.card ι*cut H k t z := by
  have hn := sub_ne_zero.mpr hne
  have he : (z-t)⁻¹ • H t + divided H t z = (z-t)⁻¹ • H z := by
    apply (smul_right_injective _ hn)
    dsimp only
    rw [smul_add,smul_inv_smul₀ hn,smul_inv_smul₀ hn,divided_eq]
    abel
  rw [cut, ← remove_pole hr _ hn, he, Matrix.det_smul, inv_pow]
  field_simp

def raw (H : ℂ → Matrix ι ι ℂ) (D : Finset ℝ) (r : ℝ → ℕ) (z : ℂ) :=
  correction D r z * (H z).det / denominator D z ^ Fintype.card ι

def localForm (H : ℂ → Matrix ι ι ℂ) (D : Finset ℝ) (r : ℝ → ℕ) (d : ℝ) (z : ℂ) :=
  correction (D.erase d) r z * cut H (r d) d z /
    denominator (D.erase d) z ^ Fintype.card ι

theorem local_eq (hd : d ∈ D) (hr : (H d).rank ≤ r d) (hz : away D z) :
    localForm H D r d z = raw H D r z := by
  have hn := sub_ne_zero.mpr (hz d hd)
  rw [localForm,raw,correct_at hd,denom_at hd,mul_pow,mul_comm ((z-d)^(r d)),
    mul_assoc,cut_eq hr (hz d hd)]
  field_simp

theorem analytic_raw (ha : hol H z) (hz : away D z) (r : ℝ → ℕ) :
    AnalyticAt ℂ (raw H D r) z := by
  exact ((analytic_correct D r z).mul (analytic_det ha)).div
    ((analytic_denom D z).pow _) (pow_ne_zero _ (denom_ne hz))

theorem analytic_local (ha : hol H d) (D : Finset ℝ) (r : ℝ → ℕ) :
    AnalyticAt ℂ (localForm H D r d) (d:ℂ) := by
  exact ((analytic_correct (D.erase d) r d).mul (analytic_cut ha _ _)).div
    ((analytic_denom (D.erase d) d).pow _) (pow_ne_zero _ (reduced_ne D d))

theorem entire (ha : ∀ z, hol H z) (hr : ∀ d ∈ D, (H d).rank ≤ r d) :
    ∃ G : ℂ → ℂ, (∀ t, AnalyticAt ℂ G t) ∧ ∀ z, away D z → G z = raw H D r z := by
  apply patch
  intro t
  by_cases ht : away D t
  · exact ⟨raw H D r,analytic_raw (ha t) ht r,fun _ _ => rfl⟩
  unfold away at ht
  push Not at ht
  obtain ⟨d,hd,rfl⟩ := ht
  exact ⟨localForm H D r d,analytic_local (ha d) D r,fun _ hz => local_eq hd (hr d hd) hz⟩

theorem entire_quotient (ha : ∀ z, hol H z) (hr : ∀ d ∈ D, (H d).rank ≤ r d) :
    ∃ G : ℂ → ℂ, (∀ t, AnalyticAt ℂ G t) ∧
      ∀ z, away D z → G z = correction D r z * ((denominator D z)⁻¹ • H z).det := by
  obtain ⟨G,hG,he⟩ := entire ha hr
  refine ⟨G,hG,?_⟩
  intro z hz
  rw [he z hz,raw,Matrix.det_smul,inv_pow]
  ring

end Spire

end Directions
