module

public import Directions.NearMinimum.CompleteObsPalette

/-!
# Few overlapping directions from observers outside the supporting conic
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound Third
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}

def grid (Q D H : ℕ) := 2+coef Q D*(Q+6*D*H)
def minimum (Q D H : ℕ) := 6000000*grid Q D H^7*Q

namespace Stage
variable (a₀ : Stage P X I T D Q)
include a₀

theorem bounds (hn : 6 ≤ P.card) (hd : 0<D) (hm : minimum Q D H ≤ P.card) :
    Size (grid Q D H) X.card (codes X).card := by
  have hq := Nat.pos_of_mul_pos_right ((show 0<P.card by omega).trans_le a₀.size_le)
  have h₁ : 2 ≤ grid Q D H := Nat.le_add_right ..
  have h₂ : 6000000*grid Q D H^7 ≤ X.card := by
    apply Nat.le_of_mul_le_mul_right _ hq
    rw [mul_comm X.card]
    exact hm.trans a₀.size_le
  have h₃ : 6 ≤ X.card := by
    have := Nat.one_le_pow 7 (grid Q D H) (by omega)
    omega
  have hg := a₀.cfg.gen.mono a₀.sub
  have h₄ := Duo.lower (A:=X) (B:=X) (by simpa using hg) (card_pos.mp (by omega))
  have h₅ : crossCodes X X ⊆ codes X := by
    intro z hz
    obtain ⟨x,hx,y,hy,h,rfl⟩ := mem_cross.mp hz
    exact code_sub_mem hx hy h
  refine ⟨h₁,h₂,by have := card_le_card h₅;omega,?_⟩
  have h₆ : coef Q D*Q ≤ 2*grid Q D H := by
    unfold grid
    linarith only [Nat.zero_le (coef Q D*Q),Nat.zero_le (coef Q D*D*H)]
  exact (a₀.chords hn hd).trans ((Nat.mul_le_mul_left _ a₀.size_le).trans
    (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ h₆))

theorem separation (hn : 6 ≤ P.card) (hd : 0<D) (hm : minimum Q D H ≤ P.card) :
    (∀ p ∈ (P \ X).erase 0, H*((old X p).card*(6*D)) ≤ P.card) ∧
    (∀ p ∈ (P \ X).erase 0, ∀ q ∈ (P \ X).erase 0, p^2≠q^2 →
      H*((shared X p q).card*(6*D)) ≤ P.card) := by
  obtain ⟨f,hf,hx,ho⟩ := a₀.standard
  have hs := a₀.bounds hn hd hm
  have hc := hf.intersections hs hx ho
  have h₁ := a₀.chords hn hd
  have h₂ (t) (he : 8*grid Q D H*t ≤ (codes X).card) : H*(t*(6*D)) ≤ P.card := by
    have hp : 0<coef Q D := by
      have hq := Nat.pos_of_mul_pos_right ((show 0<P.card by omega).trans_le a₀.size_le)
      unfold coef;positivity
    apply Nat.le_of_mul_le_mul_left _ hp
    have hu : coef Q D*(6*D*H) ≤ 8*grid Q D H := by
      unfold grid
      linarith only [Nat.zero_le (coef Q D*Q),Nat.zero_le (coef Q D*D*H)]
    linarith only [Nat.mul_le_mul_right t hu,he,h₁]
  refine ⟨fun _ hp => h₂ _ (hc.chord _ hp),fun _ hp _ hq h => h₂ _ ?_⟩
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (show grid Q D H ≤ grid Q D H^2 by simpa using Nat.pow_le_pow_right hs.pos (by decide : 1≤2)))).trans (hc.double _ hp _ hq h)

end Stage

end CompleteViews

end Directions
