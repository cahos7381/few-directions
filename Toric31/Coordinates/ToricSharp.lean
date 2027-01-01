/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TVPartition

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Module
open scoped Pointwise Topology

open Spike
variable {d n m N : ℕ} {B : Finset (Grid d)} {i : Fin d} {x y : Grid d}

theorem core_card (i : Fin d) (hN : 0<N) (n : ℕ) :
    (core i N n).card=(n+d).choose d := by
  rw [core,card_image_of_injective _ (stretch_inj hN),Spike.count]

theorem along_count (i : Fin d) (hN : 0<N) (n : ℕ) :
    ((n+1) • along i N).card = (n+1+d).choose d + (N-1)*(n+d).choose d := by
  have hc := card_union_add_card_inter (core i N (n+1)) (pieces i N n)
  rw [overlap i hN,←partition i hN,core_card i hN,core_card i hN,pieces_card i hN] at hc
  rw [show N*(n+d).choose d = (N-1)*(n+d).choose d + (n+d).choose d by
    rw [←Nat.succ_mul,show (N-1).succ=N by omega]] at hc
  omega

theorem along_card (i : Fin d) (hN : 0<N) : (along i N).card = d+N := by
  have ht := along_count i hN 0
  simp only [zero_add,one_smul,show 1+d=d+1 by omega,Nat.choose_succ_self_right,
    Nat.choose_self,mul_one] at ht
  omega

theorem freiman_sharp (i : Fin d) (hN : 0<N) (n : ℕ) :
    ((n+1) • along i N).card =
      (n+1+d).choose d + ((along i N).card-d-1)*(n+d).choose d := by
  rw [along_count i hN,along_card i hN,Nat.add_sub_cancel_left]

end Toric.Volume

end ComplexGap


end Directions.Critical
