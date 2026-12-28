module

public import Directions.NearMinimum.GapRowsPrime

/-!
# Parity and the multiplicity of a square in a finite subgroup
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

variable {U' V' H' M' Q' R' : Finset G} {u' v' m' q' : G}

def ways (n : ℕ) := if Even n then 2 else 1
def slots (n k : ℕ) := if 3 ∣ n then 3 else 4-k
def ordinary (n k : ℕ) := ways n * slots n k

def extra (n D k : ℕ) :=
  if D=2 ∧ k=1 ∧ n%6=5 then 4 else ordinary n k

def doubles (A : Finset G) := A.image (fun x => x*x)

theorem repeat_even (hg : IsFiniteSubgroup H') (hx : x' ∈ H') (hy : y' ∈ H')
    (hne : x'≠y') (he : x'*x'=y'*y') : Even H'.card := by
  let t := x'/y'
  have ht : t*t=1 := by
    unfold t
    rw [div_mul_div_comm,he,div_self']
  apply even_paired H' (t*·) (fun _ h => hg.mul_mem (hg.div_mem hx hy) h)
  · intro a _
    rw [←mul_assoc,ht,one_mul]
  intro a _ h
  exact hne (div_eq_one.mp (mul_right_cancel (show t*a=1*a by rw [one_mul];exact h)))

theorem square_ways (hg : IsFiniteSubgroup H') (hsq : SquareBound G)
    (ha : A' ⊆ H') :
    A'.card ≤ ways H'.card * (doubles A').card := by
  have he (x) (hx : x ∈ doubles A') :
      (A'.filter fun a => a*a=x).card ≤ ways H'.card := by
    unfold ways
    split
    · exact hsq _ _ (fun _ h => (mem_filter.mp h).2)
    next hn =>
      apply card_le_one.mpr
      intro a hadd b hbd
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hadd
      obtain ⟨h₃,h₄⟩ := mem_filter.mp hbd
      by_contra hne
      exact hn (repeat_even hg (ha h₁) (ha h₃) hne (h₂.trans h₄.symm))
  have ht : A'.card=∑x ∈ doubles A', (A'.filter fun a => a*a=x).card :=
    card_eq_sum_card_fiberwise (f:=fun a => a*a) (fun _ h => mem_image_of_mem _ h)
  rw [ht,mul_comm]
  exact sum_le_card_nsmul _ _ _ he

theorem doubles_sub (hg : IsFiniteSubgroup H') (ha : A' ⊆ H') :
    doubles A' ⊆ H' := image_subset_iff.mpr (fun _ h => hg.mul_mem (ha h) (ha h))

end Board

end CompleteViews

end Directions
