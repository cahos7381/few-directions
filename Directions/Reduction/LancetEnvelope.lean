module

public import Directions.Reduction.LancetExterior

/-!
# A sublinear degree forces a locally uniform logarithmic envelope to be constant
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Lancet

open scoped Classical Matrix
open Wiring Jet Polynomial Plex
variable {P S A B : Finset ℂ} {x y t z : ℂ} {d : ℝ} {m n l k r : ℕ}

open Filter
variable {ι : Type*} {L : Filter ι} {U : ι → Set ℂ[X]} {s : ι → ℝ} {F : ℂ → ℝ}

/-- A local upper bound on a disk and a lower witness at its center.
There is no need to select a maximizing polynomial continuously. -/
def Envelope (L : Filter ι) (U : ι → Set ℂ[X]) (s : ι → ℝ) (F : ℂ → ℝ) :=
  ∀ x : ℂ, x.im ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in L,
    (∃ p ∈ U i, Real.exp (s i*(F x - ε)) ≤ ‖p.eval x‖) ∧
    ∀ p ∈ U i, ∀ w : ℂ, ‖w-x‖ ≤ R → ‖p.eval w‖ ≤ Real.exp (s i*(F x + ε))

def Small (L : Filter ι) (U : ι → Set ℂ[X]) (s : ι → ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, ∀ p ∈ U i, (p.natDegree : ℝ) ≤ δ*s i

theorem exponent_compare {p : ℂ[X]} {u v R ε b : ℝ} (hr : 0 < R)
    (hb : 0 < b) (hw : Real.exp (b*(v-ε)) ≤ ‖p.eval y‖)
    (hu : ∀ w : ℂ, ‖w-x‖ ≤ R → ‖p.eval w‖ ≤ Real.exp (b*(u+ε)))
    (hd : (p.natDegree : ℝ) ≤ (ε/(1+Real.log (max 1 (‖y-x‖/R))))*b) :
    v ≤ u+3*ε := by
  let K := max 1 (‖y-x‖/R)
  have hK : 1 ≤ K := le_max_left ..
  have h₀ : 0 ≤ Real.log K := Real.log_nonneg hK
  have h₁ : Real.exp (b*(v-ε)) ≤ Real.exp (b*(u+ε)+p.natDegree*Real.log K) := by
    rw [Real.exp_add,Real.exp_natCast_mul,Real.exp_log (by linarith : 0 < K)]
    exact hw.trans (disk_bound le_rfl hr hu y)
  have h₂ := Real.exp_le_exp.mp h₁
  have h₃ : (p.natDegree : ℝ) * (1+Real.log K) ≤ ε*b := by
    apply (le_div_iff₀ (by linarith : 0 < 1+Real.log K)).mp
    rw [mul_div_right_comm]
    exact hd
  apply le_of_mul_le_mul_left _ hb
  linarith only [h₂,h₃, Nat.cast_nonneg (α:=ℝ) p.natDegree]

theorem envelope_le [L.NeBot] (hf : Envelope L U s F) (hd : Small L U s)
    (hs : ∀ᶠ i in L, 0 < s i) (hx : x.im ≠ 0) (hy : y.im ≠ 0) :
    F y ≤ F x := by
  by_contra! ha
  let ε := (F y - F x) / 4
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨R,hr,hu⟩ := hf x hx ε he
  obtain ⟨_,_,hw⟩ := hf y hy ε he
  have hl := Real.log_nonneg (le_max_left 1 (‖y-x‖/R))
  have hm := hd (ε/(1+Real.log (max 1 (‖y-x‖/R)))) (by positivity)
  obtain ⟨i,⟨_,hu'⟩,⟨⟨p,hp,hp'⟩,_⟩,hs',hm'⟩ := (hu.and (hw.and (hs.and hm))).exists
  have h := exponent_compare hr hs' hp' (hu' p hp) (hm' p hp)
  unfold ε at h
  linarith

theorem envelope_eq [L.NeBot] (hf : Envelope L U s F) (hd : Small L U s)
    (hs : ∀ᶠ i in L, 0 < s i) (hx : x.im ≠ 0) (hy : y.im ≠ 0) :
    F y = F x :=
  (envelope_le hf hd hs hx hy).antisymm (envelope_le hf hd hs hy hx)

end Lancet

end Directions
