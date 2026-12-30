module

public import Directions.Reduction.LoomLocalGlobal
public import Directions.Conic.PencilSharp

/-!
# A local slope interval containing a complete rectangle forces internal directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Jet
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Wiring.Sectors

/-- The local slope bound can use the population of W. Neither the coefficient
L nor D is multiplied by the reciprocal relative size h of W in the plane. -/
theorem jamison_local_rectangle (D q : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ h : ℕ, 0 < h → ∃ N : ℕ,
    ∀ (P W A B : Finset ℂ) (i j : ℕ), Regular P → N ≤ P.card →
      (lines P).card ≤ 2*P.card → ¬Chief P 2 →
      W ⊆ P → P.card ≤ h*W.card → A ⊆ W → B ⊆ W →
      i ≤ j → j-i ≤ D*W.card →
      (∀ x ∈ A, ∀ y ∈ B, meeting W i j x y) →
      q*(A.card*B.card) < W.card^2 + q*L*((scene W i j A A).card+W.card) :=
  local_unconditional D q

/-- If both sides are dense in W, a positive fraction of W² edges of A
have directions in this same interval. -/
theorem jamison_local_internal (D H : ℕ) (hH : 0 < H) :
    ∃ C : ℕ, 0 < C ∧ ∀ h : ℕ, 0 < h → ∃ N : ℕ,
    ∀ (P W A B : Finset ℂ) (i j : ℕ), Regular P → N ≤ P.card →
      (lines P).card ≤ 2*P.card → ¬Chief P 2 →
      W ⊆ P → P.card ≤ h*W.card → A ⊆ W → B ⊆ W →
      W.card ≤ H*A.card → W.card ≤ H*B.card →
      i ≤ j → j-i ≤ D*W.card →
      (∀ x ∈ A, ∀ y ∈ B, meeting W i j x y) →
      W.card^2 < C*(scene W i j A A).card := by
  let q := 2*H^2
  obtain ⟨L,hl,hr⟩ := local_unconditional D q
  refine ⟨2*(q*L), by unfold q;positivity,?_⟩
  intro h hh
  obtain ⟨N,hN⟩ := hr h hh
  refine ⟨max N (h*(2*(q*L))),?_⟩
  intro P W A B i j hp hn hm he hw hd ha hb hA hB hij hnum hc
  obtain ⟨hn,hg⟩ := max_le_iff.mp hn
  have hs : 2*(q*L) ≤ W.card := Nat.le_of_mul_le_mul_left (hg.trans hd) hh
  have h₁ := hN P W A B i j hp hn hm he hw hd ha hb hij hnum hc
  have h₂ : 2*W.card^2 ≤ q*(A.card*B.card) := by
    unfold q
    linarith only [Nat.mul_le_mul hA hB]
  linarith only [h₁,h₂,Nat.mul_le_mul_right W.card hs]

theorem jamison_chief_rigid (hg : General P) (hn : 2000≤P.card)
    (hm : 2*(lines P).card+3<3*P.card) (hc : Chief P 2) : fits P :=
  ViewPencils.chief_fits hg hn hm hc

end Directions
