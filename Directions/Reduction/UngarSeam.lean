module

public import Directions.Reduction.UngarOutside

/-!
# Crossing the cut of a half-turn
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Ungar

open scoped Classical
open Wiring Grid
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d : ℝ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

def circle (P : Finset ℂ) (h i k t : ℕ) :=
  Band P h (slot P (t%(slopeSet P).card)) i k

theorem sep.seam (hp : sep P) (hh : P.card = 2*h) :
    Band P h (slot P (slopeSet P).card) i k ↔ Band P h (slot P 0) i k := by
  have hn {x} (hx : x∈P) :
      near h k (slot P (slopeSet P).card x) ↔ near h k (slot P 0 x) := by
    rw [hp.reverse hx,(hp.board 0).flip_near hx hh]
  exact ⟨fun hb => ⟨hb.le,fun hx hy he ha hb' =>
            hb.edge hx hy he ((hn hx).mpr ha) ((hn hy).mpr hb')⟩,
         fun hb => ⟨hb.le,fun hx hy he ha hb' =>
            hb.edge hx hy he ((hn hx).mp ha) ((hn hy).mp hb')⟩⟩

theorem sep.wrap (hp : sep P) (hh : P.card = 2*h) (hm : 0 < (slopeSet P).card) :
    circle P h i k (s+1) ↔ Band P h (slot P (s%(slopeSet P).card+1)) i k := by
  unfold circle
  rw [← Nat.mod_add_mod]
  have h := Nat.mod_lt s hm
  rcases lt_or_eq_of_le (show s%(slopeSet P).card+1 ≤ (slopeSet P).card by omega) with ht|ht
  · rw [Nat.mod_eq_of_lt ht]
  rw [ht,Nat.mod_self,hp.seam hh]

theorem sep.forward (hp : sep P) (hh : P.card = 2*h) (hm : 0 < (slopeSet P).card)
    (hb : circle P h i (k+1) s) (he : i ≠ s%(slopeSet P).card) :
    circle P h i k (s+1) :=
  (hp.wrap hh hm).mpr (Band.shrink hb (hp.shift _) hp hh he)

theorem sep.backward (hp : sep P) (hh : P.card = 2*h) (hm : 0 < (slopeSet P).card)
    (hb : circle P h i (k+1) (s+1)) (he : i ≠ s%(slopeSet P).card) :
    circle P h i k s :=
  ((hp.wrap hh hm).mp hb).shrink (hp.shift _).swap hp hh he

end Ungar

end Directions
