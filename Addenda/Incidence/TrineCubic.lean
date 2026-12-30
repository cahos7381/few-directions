module

public import Addenda.Incidence.Trine4Transfer

/-!
# A lower bound of order three in the complement of the dominant value
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine

open Atoms Frequency Tangencies Generic
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' : ℂ}

open Quartic Spectrum Chord

theorem TripleSet.rare (Q : TripleSet h Y) (hh : 55000 ≤ h) (he : square h Y) :
    seat h (key Y) ∈ others (h+2) := by
  have hl := Q.extras (by omega) he
  obtain ⟨_,_,_,_,hs,_,_⟩ := Q.model_one (by omega)
  refine among ?_ ?_ ?_ (by omega) hs
  · rw [Nat.add_sub_cancel];omega
  · rw [Nat.add_sub_cancel]
    have hu := Four.bound Q (by omega)
    have ht := Four.below (by omega : 40<h)
    omega
  rw [Nat.add_sub_cancel,Generic.target]
  omega

theorem cubic (hh : 55000 ≤ h) (hv : Even h) :
    h.choose 3 ≤ 4*(others (h+2)).ncard + 2*(h.choose 2*fee h) := by
  have hp : 0<h := by omega
  have hn : 55002 ≤ h+2 := by omega
  have hf := (Quartic.upper hn (hv.add (by decide))).1
  have ha : (viable h).card ≤ 2*(others (h+2)).ncard + h.choose 2*fee h := by
    apply Four.lift_to_set (by omega) hv _ (hf.subset Set.sdiff_subset)
    · exact fun _ hy Q => Q.rare hh (mem_filter.mp hy).2
    exact fun _ hy => mem_powersetCard.mp (mem_filter.mp hy).1
  have := half hp hv
  omega

end Trine

end Trace

end Directions
