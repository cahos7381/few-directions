module

public import Directions.Conic.CompassOdd

/-!
# Both exact angular windows of a single run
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

open Real (pi)
variable {α β δ : ℝ}

def SingleWindow (n : ℕ) (g : ℂ) :=
  ((n-1:ℕ):ℝ)*angle g<2*pi ∨ ((n-1-n%2:ℕ):ℝ)*(pi-angle g)<pi

theorem run_window (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct g (2*n-2)) :
    Attained (arc g n) 2 ↔ SingleWindow n g := by
  obtain ⟨ha,hb⟩ := hd.range hg (by omega)
  have he : ((n-2:ℕ):ℝ)+1=((n-1:ℕ):ℝ) := by
    exact_mod_cast (show n-2+1=n-1 by omega)
  rw [single_extrema hn hg hd,high_one_iff hg ha hb (by omega),he,SingleWindow]
  apply or_congr_right
  by_cases h : n%2=0
  · rw [high_two_iff hg ha hb (by omega) (by omega),he,h]
    simp
  have hh : n%2=1 := by omega
  rw [low_one_iff hg ha hb (by omega) (by omega),hh,show n-1-1=n-2 by omega]
  simp

end Turn.Shapes

end Directions
