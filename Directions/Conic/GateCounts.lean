module

public import Directions.Conic.GateParts

/-!
# Explicit multiplicities in both affine models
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


theorem tally_single (hn : 5≤n) (hd : Distinct g (2*n-2)) (hg : g≠0)
    (hr : r<2*n-2) : tally (arc g n) (g^r)=teeth n r :=
  tally_power hd hg (by omega) (by omega) hr

theorem tally_inside (hn : 5≤n) (hd : Distinct (g^2) (n-1)) (hg : g≠0)
    (hr : r<n-1) : tally (doubleArc g n) (g^r)=teeth ((n+1)/2) r+teeth (n/2) r := by
  have hd' : Distinct (g^2) ((n+1)/2+n/2-1) := by rw [show (n+1)/2+n/2=n by omega];exact hd
  have hd'' : Distinct (g^2) (n/2+(n+1)/2-1) := by rw [add_comm];exact hd'
  rw [doubleArc,split_tally hd' hg (by omega) (by omega),same_part hd' hg (by omega)
    (by omega) (by omega) (by omega),same_part hd'' hg (by omega) (by omega) (by omega) (by omega)]

theorem tally_between (hn : 5≤n) (hd : Distinct (g^2) (n-1)) (hg : g≠0)
    (hr : r<n-1) : tally (doubleArc g n) (-g^r)=2*width ((n+1)/2) (n/2) r := by
  have hd' : Distinct (g^2) ((n+1)/2+n/2-1) := by rw [show (n+1)/2+n/2=n by omega];exact hd
  have hd'' : Distinct (g^2) (n/2+(n+1)/2-1) := by rw [add_comm];exact hd'
  rw [doubleArc,split_tally hd' hg (by omega) (by omega),←neg_one_mul,
    other_part hd' hg (by omega) (by omega) (by omega) (by omega),
    other_part hd'' hg (by omega) (by omega) (by omega) (by omega)]
  unfold width
  omega

end Turn.Shapes

end Directions
