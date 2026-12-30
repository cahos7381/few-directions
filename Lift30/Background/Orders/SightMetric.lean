module

public import Lift30.Background.Orders.SightOrdinary

/-!
# Forcing a Euclidean regular polygon in the measured coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

theorem obstruction (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (hf : ¬regular P (lines P).card) (hh : 0<h) :
    thin P h (Nat.sqrt (54*(lines P).card)) := by
  intro A ha u v hu hv
  by_contra! hs
  have h₁ := Jet.lower hg (by omega)
  have h₂ : 54*(lines P).card < A.card^2 := by
    rw [sq]
    exact lt_of_not_ge (fun he => hs.not_ge (Nat.le_sqrt.mpr he))
  have h₃ : 5 ≤ A.card := by
    by_contra! hc
    have := Nat.pow_le_pow_left hc.le 2
    omega
  obtain ⟨G,hG⟩ := plane (v:=v) hu
  have he : A.image G ⊆ roots h := image_subset_iff.mpr (fun x hx => by rw [hG];exact hv x hx)
  obtain ⟨F,hF⟩ := Ray.force hg hn hm ha hh he (Or.inl h₂.le)
  exact hf (promote hh h₃ ha hu hv (by omega) hF)

theorem offset (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (hf : ¬regular P (lines P).card) (hh : 0<h) :
    (edges P h - P.card*(3*(Nat.sqrt (54*(lines P).card)+2)))^3 ≤ P.card^5*charge :=
  graph hg hh (obstruction hg hn hm hf hh)

theorem error (hn : 2000 ≤ n) (hs : k^2 ≤ 81*n) :
    (n*(3*(k+2)))^3 ≤ n^5*900 := by
  have hu : (3*(k+2))^2 ≤ 900*n := by
    nlinarith [sq_nonneg ((k:ℤ)-18)]
  have ht : 3*(k+2) ≤ n := by nlinarith
  have hx := Nat.mul_le_mul hu ht
  rw [mul_pow]
  linarith only [Nat.mul_le_mul_left (n^3) hx]

def constant := 8*(charge+900)

theorem combine (h₁ : (s-t)^3 ≤ n^5*charge) (h₂ : t^3 ≤ n^5*900) :
    s^3 ≤ n^5*constant := by
  rcases le_total t (s-t) with ha|ha
  · have he := Nat.pow_le_pow_left (by omega : s ≤ 2*(s-t)) 3
    rw [mul_pow] at he
    unfold constant
    linarith only [he,h₁,Nat.zero_le (n^5)]
  have he := Nat.pow_le_pow_left (by omega : s ≤ 2*t) 3
  rw [mul_pow] at he
  unfold constant
  linarith only [he,h₂,Nat.zero_le (n^5 * charge)]

theorem rational_bound (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (hf : ¬regular P (lines P).card) (hh : 0<h) :
    (edges P h)^3 ≤ P.card^5 * constant :=
  combine (offset hg hn hm hf hh) (error hn ((Nat.sqrt_le' _).trans (by omega)))

end Sight

end Directions
