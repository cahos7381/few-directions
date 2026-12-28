module

public import Directions.Reduction.SpireCancellation

/-!
# Evaluating the entire numerator of a signed moment sum at a real direction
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

theorem subset_regular (hp : Regular P) (hs : A ⊆ P) : Regular A :=
  ⟨hp.gen.mono hs,hp.sep.mono hs⟩

def atom (P A : Finset ℂ) (ψ : ℂ → ℂ) (t x : ℂ) : ℂ :=
  plug t (Jet.weight P x) * plug t (Jet.weight A x) * ψ (project t x)

def powerTerm (P A : Finset ℂ) (ψ : ℂ → ℂ) (t : ℂ) (k : ℕ) (x : ℂ) : ℂ :=
  atom P A ψ t x * project t x ^ k

def node (P A : Finset ℂ) (σ ψ : ℂ → ℂ) (t : ℂ) (k : ℕ) :=
  ∑ x ∈ A, σ x * powerTerm P A ψ t k x

theorem node_idle (ha : Regular A) (hd : d ∈ slopeSet A) (hx : x ∈ A)
    (hm : mate A d x = x) (P : Finset ℂ) (ψ : ℂ → ℂ) (k : ℕ) :
    powerTerm P A ψ d k x = 0 := by
  have h : plug d (Jet.weight A x) = 0 := by
    rw [real_plug,idle_zero ha hd hx hm,ofReal_zero]
  simp [powerTerm,atom,h]

theorem node_equal (hp : Regular P) (hs : A ⊆ P) (hd : d ∈ slopeSet A) (hx : x ∈ A)
    (ψ : ℂ → ℂ) (k : ℕ) :
    powerTerm P A ψ d k (mate A d x) = powerTerm P A ψ d k x := by
  by_cases he : x = mate A d x
  · rw [← he]
  have ht := mate_slope hd he
  have ha := subset_regular hp hs
  have hy := mate_mem hx d
  rw [powerTerm,powerTerm,atom,atom,opposed hp (hs hx) (hs hy) he ht,
      opposed ha hx hy he ht,coincide ha hx hy he ht,neg_mul_neg]

theorem node_retained (hp : Regular P) (hs : A ⊆ P) (hd : d ∈ slopeSet A)
    (σ ψ : ℂ → ℂ) (k : ℕ) :
    node P A σ ψ d k =
      ∑ x ∈ retained A σ d, (σ x + σ (mate A d x))*powerTerm P A ψ d k x :=
  reduction (subset_regular hp hs) d σ (powerTerm P A ψ d k)
    (fun _ hx hm => node_idle (subset_regular hp hs) hd hx hm P ψ k)
    (fun _ hx => node_equal hp hs hd hx ψ k)

end Spire

end Directions
