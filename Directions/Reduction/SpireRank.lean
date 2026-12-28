module

public import Directions.Reduction.SpireNode

/-!
# Each retained edge contributes at most one to the matrix rank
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

def principalPart (P A : Finset ℂ) (l : ℕ) (σ ψ : ℂ → ℂ) (t : ℂ) :
    Matrix (Fin l) (Fin l) ℂ :=
  Matrix.of fun i j => node P A σ ψ t (i.val+j.val)

def single (l : ℕ) (z c : ℂ) : Matrix (Fin l) (Fin l) ℂ :=
  Matrix.vecMulVec (fun i => c*z^i.val) (fun j => z^j.val)

theorem single_apply (z c : ℂ) (i j : Fin l) :
    single l z c i j = c*z^(i.val+j.val) := by
  rw [single,Matrix.vecMulVec_apply,pow_add,mul_assoc]

theorem sum_rank (S : Finset ℂ) (f g : ℂ → ℂ) (l : ℕ) :
    (∑ x ∈ S, single l (f x) (g x)).rank ≤ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha,card_insert_of_notMem ha,add_comm S.card]
    apply (MaxVol.rank_plus ..).trans
    exact Nat.add_le_add (Matrix.rank_vecMulVec_le ..) ih

theorem node_matrix (hp : Regular P) (hs : A ⊆ P) (hd : d ∈ slopeSet A)
    (σ ψ : ℂ → ℂ) (l : ℕ) :
    principalPart P A l σ ψ d =
      ∑ x ∈ retained A σ d, single l (project d x)
        ((σ x + σ (mate A d x))*atom P A ψ d x) := by
  ext i j
  rw [principalPart,Matrix.of_apply,node_retained hp hs hd,Matrix.sum_apply]
  apply sum_congr rfl
  intro x _
  rw [single_apply,powerTerm,mul_assoc]

theorem charge (hp : Regular P) (hs : A ⊆ P) (hd : d ∈ slopeSet A)
    (σ ψ : ℂ → ℂ) (l : ℕ) :
    (principalPart P A l σ ψ d).rank ≤ (links A σ d).card := by
  rw [node_matrix hp hs hd, ← links_count (subset_regular hp hs) hd]
  exact sum_rank _ _ (fun x => (σ x + σ (mate A d x))*atom P A ψ d x) _

end Spire

end Directions
