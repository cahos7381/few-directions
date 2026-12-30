module

public import Lift30.Background.Groups.BeadAll

/-!
# Exact affine and labelled counts at the two-missing-label boundary
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Turn.Rim Turn.Neck
variable {T U V : Finset ℂ} {δ β a b : ℂ} {d : ℕ}

theorem jamison_border_pair (hh : 0<h) (a b : ℂ) :
    (withPair (2*h) a b).card=
      if a∈roots h ∧ orderOf (b/a)∈oddOrders h then 2^(h/orderOf (b/a)-1) else 0 :=
  prescribed hh a b

theorem jamison_border_labelled (hn : 5≤n) :
    ((powersetCard n (roots (2*n-2))).filter fun S =>
      (lines S).card=2*n-4).card=labelledCount (n-1) := by
  simpa only [labelled,show n-1+1=n by omega,show 2*(n-1)=2*n-2 by omega,
    show 2*n-2-2=2*n-4 by omega] using labelled_total (by omega : 4≤n-1)

theorem jamison_border_ratio (f : Pair S r d δ) (h : T∈family (2*r*d) β)
    (hc : 5≤S.card) (he : affineClass S=affineClass T) : β=δ ∨ β=δ⁻¹ :=
  ratio_invariant f h hc he

theorem jamison_border_equiv (s : Slice U r) (t : Slice V r) (hd : 1<d) (ho : Odd d)
    (hg : IsPrimitiveRoot δ d) (hc : 4≤r*d) :
    affineClass (make r d δ U)=affineClass (make r d δ V) ↔
      U=V ∨ -U=V ∨ U⁻¹=V ∨ -U⁻¹=V :=
  make_equiv s t hd ho hg hc

theorem jamison_border_fixed (hr : 0<r) (hd : 1<d) (ho : Odd d)
    (hg : IsPrimitiveRoot δ d) (hc : 4≤r*d) :
    ((family (2*r*d) δ).image affineClass).card=necklaces r :=
  forms_count hr hd ho hg hc

theorem jamison_border_classes (hn : 5≤n) :
    (Moduli.host n (2*n-4) (2*n-2)).card=
      ∑ d∈oddOrders (n-1), (d.totient/2)*necklaces ((n-1)/d) :=
  border_total hn

end Directions
