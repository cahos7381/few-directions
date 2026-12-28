module

public import Directions.NearMinimum.GapRowsTwo

/-!
# Number of starts left after charging the other classes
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

def fullSize (n t : ℕ) := if t=0 then n else n+t-3

theorem catch_six (hd : 3∣n+1) : 4 ≤ extra n 2 1 := by
  by_cases he : Even n
  · apply le_trans _ extra_ordinary
    unfold ordinary ways slots
    simp only [he,↓reduceIte]
    split <;> decide
  rw [Nat.even_iff] at he
  have h : n%6=5 := by omega
  simp [extra,h]

theorem allowance (hg : IsFiniteSubgroup H') (hsq : SquareBound G)
    (ha : A' ⊆ H') (ha' : A'.Nonempty) (hv : V'.card=3) (hs : V' ⊆ H') (ho : 1∈V')
    (hn : 3≤n) (hd : 2≤D) (hk : 1≤k) (hl : k≤3)
    (ht : H'.card=n+M'.card) (hm : M'.card ≤ 2) (he : Disjoint A' M')
    (hq : D*M'.card+k ≤ Q'.card)
    (hw : ∀ x ∈ A', Q' ⊆ translate x M' ∪ translate (x*x) V') :
    (D-1)*fullSize n M'.card+A'.card ≤ (D-1)*n+extra n D k := by
  have hu := vacancy hv ha' hw
  have hb : 4-k ≤ extra n D k := extra_bound hk hl
  obtain h|h|h : M'.card=0 ∨ M'.card=1 ∨ M'.card=2 := by omega
  · rw [h,add_zero] at ht
    rw [h,mul_zero,zero_add] at hq
    have hw' (x) (hx : x ∈ A') : Q' ⊆ translate (x*x) V' := by
      simpa [card_eq_zero.mp h,translate] using hw x hx
    have hc := unpunctured hg hsq ha hv hs hk hl hq hw'
    rw [ht] at hc
    simpa only [h,fullSize,↓reduceIte] using Nat.add_le_add_left (hc.trans extra_ordinary) ((D-1)*n)
  · rw [h,mul_one] at hq
    rw [h] at hu ht
    have hf : (D-1)*n=(D-1)*fullSize n M'.card+(D-1)*2 := by
      rw [←Nat.mul_add,h]
      have : n=fullSize n 1+2 := by simp [fullSize];omega
      exact congrArg ((D-1)*·) this
    rw [hf,add_assoc]
    apply Nat.add_le_add_left
    obtain ⟨w,hw'⟩ := card_eq_one.mp h
    by_cases h₁ : 4≤Q'.card
    · have hc := card_le_card (fitted_card hv (show w∈M' by simp [hw'])
        (by omega : M'.card+3 ≤ Q'.card) hw)
      rw [card_translate] at hc
      omega
    by_cases h₂ : 6≤A'.card
    · have hr := triple_single hg hsq ha hv hs (by omega : Q'.card=3)
        (m':=w) (by rwa [←hw']) h₂
      rw [ht] at hr
      have := catch_six hr.1
      rw [show D=2 by omega,show k=1 by omega]
      omega
    omega
  rw [h] at hq hu
  have hr := double_hole hg ha h he hv ho (by omega : 5 ≤ Q'.card) hw
  rw [show D=2 by omega,h]
  rw [show D=2 by omega] at hb
  simp [fullSize]
  omega

end Board

end CompleteViews

end Directions
