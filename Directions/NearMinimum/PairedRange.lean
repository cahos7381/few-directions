module

public import Directions.NearMinimum.TrimmedMotion

/-!
# A double-pole construction from two directions below twice the size to three times the size
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trim

open Cardinal

variable {n k m j h b f i l : ℕ}

theorem band_aux (hh : 4 ≤ h) (he : Even h) (hi : i ≤ l) (hb : b ≤ i)
    (hf : 2*l+4+2*f ≤ h) (hk : k+i+b = 2*l)
    (hn : n+i+f+b = h+2) (hd : h+6 < 2*n) (hm : m+2*b = 2*h ∨ m+2*b = 2*h+1) :
    Cardinal.mk (multiClasses n k m) = 𝔠 := by
  have h0 : 0 < h := by omega
  have a := Moving.regular_focus (show 2*l+3 ≤ h by omega)
  obtain ⟨A,hA,hc,hs⟩ := choose a h0 he hi hb hf hk
  have hr := OneLayer.of_dense h0 hA.sub (by omega)
  rw [show n = A.card+2 by omega]
  rcases hm with hm'|hm'
  · rw [show m = 2*h-2*b by omega]
    exact hA.tangent hh he hr a hs
  rw [show m = 2*h + 1 - 2*b by omega]
  exact hA.free hh he hr a hs

theorem band (hn : 11 ≤ n) (hk : k+6 ≤ n) (hs : n ≤ 2*k+1)
    (hj : 1 ≤ j) (hj' : 2*j ≤ n) (hw : 2 ≤ j ∨ Odd n ∨ Even k)
    (hm : m+4 = 2*n+2*j ∨ m+3 = 2*n+2*j) :
    Cardinal.mk (multiClasses n k m) = 𝔠 := by
  let b := (n+j)%2
  let f := (n+k)%2
  let i := j-f
  let l := (k+i+b)/2
  let h := n+j+b-2
  rw [Nat.odd_iff,Nat.even_iff] at hw
  have h₁ : b ≤ 1 := by unfold b;omega
  have h₂ : f ≤ 1 := by unfold f;omega
  have h₃ : b+f ≤ j := by unfold b f;omega
  have h₄ : i+f = j := by unfold i;omega
  have h₅ : 2*l = k+i+b := by unfold l i b f;omega
  have h₆ : k+6+f ≤ n := by unfold f;omega
  have h₇ : h+2 = n+j+b := by unfold h;omega
  have he : Even h := by rw [Nat.even_iff];unfold h b;omega
  exact band_aux (by omega : 4 ≤ h) he (i := i) (f := f) (l := l) (b := b)
    (by omega) (by omega) (by omega) h₅.symm (by omega) (by omega) (by omega)

theorem middle_range (hk : k+6 ≤ n) (hs : n ≤ 2*k+1)
    (hl : 2*n ≤ m+2) (hw : 2*n ≤ m ∨ Odd n ∨ Even k) (hu : m+4 ≤ 3*n) :
    Cardinal.mk (multiClasses n k m) = 𝔠 := by
  apply band (j := (m+4-2*n)/2) (by omega) hk hs (by omega) (by omega) _ (by omega)
  exact hw.imp_left (fun h => by omega)

end Trim

end Directions
