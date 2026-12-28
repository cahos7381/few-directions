module

public import Directions.Conic.FormModel

/-!
# Short periods and power intervals
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


def Distinct (g : ℂ) (k : ℕ) := ∀ j, 0<j → j<k → g^j≠1

theorem Distinct.inj (hd : Distinct g k) (hg : g≠0) (hi : i<k) (hj : j<k)
    (he : g^i=g^j) : i=j := by
  have hs (u v : ℕ) (hu : u<v) (hv : v<k) (hh : g^u=g^v) : False := by
    apply hd (v-u) (by omega) (by omega)
    apply mul_left_cancel₀ (pow_ne_zero u hg)
    rw [←pow_add,Nat.add_sub_of_le hu.le,mul_one,hh]
  rcases lt_trichotomy i j with h|h|h
  · exact (hs i j h hj he).elim
  · exact h
  exact (hs j i h hi he.symm).elim

theorem Distinct.card (hd : Distinct g k) (hg : g≠0) (hn : n≤k) :
    (arc g n).card=n := by
  rw [arc,card_image_of_injOn,card_range]
  exact fun _ hi _ hj he => hd.inj hg ((mem_range.mp hi).trans_le hn)
    ((mem_range.mp hj).trans_le hn) he

theorem power_root (hj : 0<j) (hp : g^j=1) (l : ℕ) : g^l∈roots j := by
  rw [mem_roots hj,←pow_mul,mul_comm,pow_mul,hp,one_pow]

theorem arc_card_le (g : ℂ) (p : ℕ) : (arc g p).card≤p := by
  exact card_image_le.trans_eq (card_range _)

theorem full_arc (hn : (arc g p).card=p) (hi : i<p) (hj : j<p) (he : g^i=g^j) : i=j :=
  (card_image_iff.mp (show (arc g p).card=(range p).card by rwa [card_range]))
    (mem_range.mpr hi) (mem_range.mpr hj) he

end Turn.Shapes

end Directions
