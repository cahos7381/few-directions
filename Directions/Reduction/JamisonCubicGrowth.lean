module

public import Directions.Reduction.LancetRates

/-!
# Degree and logarithmic rigidity for cubic Hankel projections
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Matrix Topology
open Filter Lancet Polynomial Wiring Plex
variable {P : Finset ℂ} {l : ℕ} {x y : ℂ}

/-- With arbitrary fixed factors on the entries, including the factors
converting monic direction polynomials to normalized direction forms. -/
theorem jamison_cubic_growth (hp : Regular P) (hn : 0 < P.card)
    (a : Fin l → Fin l → ℂ) (Z : Matrix (Fin l) (Fin l) ℂ) :
    ∃ G : ℂ[X], G.natDegree ≤ l*(l-1) + l*(2*(lines P).card+3-3*P.card) ∧
      ∀ t : ℂ, t.im ≠ 0 → G.eval t = (matrixAt P l a t + Z).det :=
  polynomial_det hp hn a Z

/-- A growth bound valid at every nonreal parameter, given an upper bound
on just one disk that avoids the real line. -/
theorem jamison_cubic_disk (hp : Regular P) (hn : 0 < P.card)
    (a : Fin l → Fin l → ℂ) (Z : Matrix (Fin l) (Fin l) ℂ)
    {R M : ℝ} (hr : 0 < R) (hx : R < |x.im|)
    (hy : y.im ≠ 0) (hu : ∀ w : ℂ, ‖w-x‖ ≤ R → ‖(matrixAt P l a w + Z).det‖ ≤ M) :
    ‖(matrixAt P l a y + Z).det‖ ≤
      M*(max 1 (‖y-x‖/R))^(l*(l-1)+l*(2*(lines P).card+3-3*P.card)) := by
  obtain ⟨G,hd,he⟩ := polynomial_det hp hn a Z
  rw [← he y hy]
  apply disk_bound hd hr
  intro w hw
  have hw' : w.im ≠ 0 := by
    intro hm
    have h := (Complex.abs_im_le_norm (w-x)).trans hw
    rw [sub_im,hm,zero_sub,abs_neg] at h
    exact hx.not_ge h
  rw [he w hw']
  exact hu w hw

/-- This is conditional on a locally uniform exponential envelope.
The filter can encode a limit in n followed by a small-fraction limit. -/
theorem jamison_cubic_rate {ι : Type*} {L : Filter ι} [L.NeBot]
    {U : ι → Sample} {F : ℂ → ℝ} (h : Regime L U)
    (hf : Envelope L (Lancet.family ∘ U) (Lancet.scale ∘ U) F) :
    Tendsto (fun i => ((lines (U i).points).card:ℝ)/(U i).points.card) L (𝓝 (3/2)) ∧
    ∀ x y : ℂ, x.im ≠ 0 → y.im ≠ 0 → F x = F y :=
  ⟨regime_ratio h hf, fun _ _ hx hy => regime_constant h hf hx hy⟩

end Directions
