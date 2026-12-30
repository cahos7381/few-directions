module

public import Lift30.Background.Groups.ChainSeven

/-!
# The exact affine-class count for ellipse sets, with consequences for arbitrary planar configurations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Turn.Brace Turn.Neck Cardinal

/-- Classification by actual cardinality, including the infinite case. -/
theorem jamison_ellipse_cardinality (hn : 5≤n) :
    Cardinal.mk (Moduli.classes n m)=
      if Moduli.Rigid n m then (finiteCount n m : Cardinal) else 𝔠 :=
  cardinality hn

theorem jamison_ellipse_count (hn : 5≤n) (hf : (Moduli.classes n m).Finite) :
    (Moduli.classes n m).ncard=
      if n≤m ∧ m+4≤2*n then
        braceletCount m n+(if m+4=2*n then borderCount (n-1) else 0)
      else 0 :=
  count_finite hn hf

theorem jamison_polygon_count (hn : 5≤n) (hN : 5≤N) :
    ((powersetCard n (roots N)).image affineClass).card=braceletCount N n :=
  bracelet_formula hn hN

theorem jamison_dense_order (hp : 5≤P.card) (hN : 0<N) (hs : N<2*P.card)
    (hf : FitsOrder P N) : ExactOrder P N :=
  dense_exact hp hN hs hf

theorem jamison_plane_count (hk : 2*10^14*(k+1)≤n) :
    (plane n (n+k)).Finite ∧ (plane n (n+k)).ncard=braceletCount (n+k) n :=
  near_count hk

theorem jamison_plane_many (hn : 5≤n) (hi : ¬Moduli.Rigid n m) :
    Cardinal.mk (plane n m)=𝔠 :=
  many hn hi

theorem jamison_seven_ten :
    (Moduli.classes 7 10).Finite ∧ (Moduli.classes 7 10).ncard=9 :=
  Brace.seven

end Directions
