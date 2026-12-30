module

public import Lift30.Background.Groups.SpanNine

/-!
# Nearest integer of the required parity and the resulting loss
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Join

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Full
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {s z M L₀ : ℕ}

def pitch (n : ℕ) := (n+26)/23-((n+26)/23+n)%2
def spine (n : ℕ) := (n-13*pitch n)/2
def reach (n : ℕ) := score (pitch n) (spine n)

theorem pick (hn : 65≤n) :
    3≤pitch n ∧ 13*pitch n+2*spine n=n ∧
    23*pitch n≤n+3+23 ∧ n+3≤23*pitch n+23 ∧ n/23≤pitch n+1 := by
  unfold spine pitch
  omega

theorem score_exact (h : 13*a+2*b=n) :
    23*score a b+(23*a)^2*6=
      12*(23*a)*(n+3) := by
  rw [←h]
  unfold score
  ring

theorem rounded (hn : 65≤n) : 6*(n+3)^2≤23*(reach n+138) := by
  obtain ⟨-,h,h₁,h₂,-⟩ := pick hn
  have he := score_exact h
  have ha : 0≤((n:ℤ)+3+23-23*pitch n)*(23*pitch n+23-((n:ℤ)+3)) :=
    mul_nonneg (by omega) (by omega)
  unfold reach
  zify at he ⊢
  nlinarith

end Turn.Join

end Directions
