module

public import Directions.NearMinimum.WireFlight

/-!
# Nine consecutive directions give a complete four by six array of crossings
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

def across (P : Finset ℂ) (s : ℕ) (p : ℂ) (i : ℕ) := next P (s+i) p
def along (P : Finset ℂ) (s : ℕ) (p : ℂ) (j : ℕ) := next P (s+j) (next P s p)

structure Good (P : Finset ℂ) (s : ℕ) (p : ℂ) : Prop where
  first : busy P s p
  columns : ∀ i<6, busy P s (across P s p i)
  rows : ∀ j<4, busy P s (along P s p j)

namespace Good
variable (h : Good P s p)
include h

theorem member : p∈P := h.first.mem

theorem vertical (hi : i<6) : Edge P (s+i) p (across P s p i) :=
  (h.first _ (by omega)).next

theorem horizontal (hj : j<4) : Edge P (s+j) (across P s p 0) (along P s p j) :=
  (h.columns 0 (by decide) j (by omega)).next

theorem different (hi : i<6) (hj : j<6) (he : across P s p i=across P s p j) : i=j := by
  have ht := h.vertical hi
  rw [he] at ht
  exact Nat.add_left_cancel (ht.index (h.vertical hj))

theorem separate (hi : i<4) (hj : j<4) (he : along P s p i=along P s p j) : i=j := by
  have ht := h.horizontal hi
  rw [he] at ht
  exact Nat.add_left_cancel (ht.index (h.horizontal hj))

end Good

theorem along_zero (hP : Regular P) : along P s p 0=p := hP.reverse _ _

namespace Regular
variable (hP : Regular P)
include hP

theorem column_formula (h : Good P s p) (hi : i<6) :
    step P s (across P s p i)= -step P s p ∧
    place P s (across P s p i)=place P s p+(2*(i:ℤ)+1)*step P s p :=
  hP.track_pair h.first (h.columns i hi) (by omega) (h.vertical hi)

theorem row_formula (h : Good P s p) (hj : j<4) :
    step P s (along P s p j)=step P s p ∧
    place P s (along P s p j)=place P s p-2*(j:ℤ)*step P s p := by
  obtain ⟨h₀,h₁⟩ := hP.column_formula h (i:=0) (by decide)
  have he := hP.track_pair (h.columns 0 (by decide)) (h.rows j hj) (by omega) (h.horizontal hj)
  rw [h₀,h₁] at he
  constructor
  · exact he.1.trans (neg_neg _)
  linear_combination he.2

theorem array (h : Good P s p) (hi : i<6) (hj : j<4) :
    Edge P (s+(i+j)) (along P s p j) (across P s p i) := by
  obtain ⟨hs,hr⟩ := hP.row_formula h hj
  obtain ⟨ht,hc⟩ := hP.column_formula h hi
  have hb : i+j<9 := by omega
  obtain ⟨z,hz⟩ := h.rows j hj (i+j) hb
  have he := (hP.swap hz).2.2.1
  have hx : z=across P s p i := by
    apply hP.place_inj (s+(i+j)) hz.snd (h.columns i hi).mem
    rw [he,hP.sign (h.rows j hj) hb,hP.track (h.rows j hj) hb.le,
      hP.track (h.columns i hi) hb.le,hs,hr,ht,hc,Nat.cast_add]
    ring
  exact hx ▸ hz

end Regular

end Wiring

end Directions
