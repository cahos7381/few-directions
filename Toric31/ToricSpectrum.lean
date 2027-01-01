/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.ToricRigidity

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric

open Label
variable {L : Finset ℂ} {d f : ℕ} {q : Fin d → ℂ} {B : Finset (Grid d)}


open Fibres Levels
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {k r : ℕ} {v : Fin r → ℂ} {κ a : ℝ}

open Real Label.General
open scoped Pointwise Topology
variable {g : Fin d → ℂ}

open GrowthTypes
variable {s D : ℕ} {b : Bool}

open IntermediateField
variable {U : Finset ℂ} {i : Fin d} {m n : ℕ}

def Allowed (d n D : ℕ) : Prop :=
  3≤n ∧ (D=0 ∨ (n=d+1 ∧ D<d) ∨ d+2≤n)

theorem necessity (ht : Admissible T) (hd : 1≤d) (hl : Free.limitAt T d D) :
    Allowed d T.card D := by
  refine ⟨external_three ht,?_⟩
  by_cases hD : D=0
  · exact Or.inl hD
  have hh := (positive_order ht.external hd (Nat.pos_of_ne_zero hD) hl).2.card_minimum ht
  by_cases hm : T.card=d+1
  · obtain ⟨r,⟨hr,hu⟩,_⟩ := Free.spectrum ht.external hm hd
    exact Or.inr (Or.inl ⟨hm,hl.unique hd hu ▸ hr⟩)
  exact Or.inr (Or.inr (by omega))

theorem realize_zero (hd : 1≤d) (hn : 3≤n) :
    ∃ T : Finset Point, T.card=n ∧ RealModel.RealTemplate T ∧
      (∀ w∈T,0<w.2.re) ∧ Admissible T ∧ Free.limitAt T d 0 := by
  let s := n-1
  have hs : 2≤s := by unfold s;omega
  obtain ⟨T,hc,hg,ht,hp,ha,hl⟩ := Free.coefficients (d:=1) le_rfl hs (by omega) (by omega : 0<s)
  refine ⟨T,hc.trans (by unfold s;omega),ht,hp,ha,?_⟩
  by_cases hx : d=1
  · exact hx.symm ▸ hl
  apply Free.height_zero ha.external (by omega) hd
  rintro ⟨ht',hl'⟩
  have := Free.rank_bound ht' hg.le hl'
  omega

theorem spectrum (hd : 1≤d) :
    (∃ T : Finset Point, T.card=n ∧ RealModel.RealTemplate T ∧
      (∀ w∈T,0<w.2.re) ∧ Admissible T ∧ Free.limitAt T d D) ↔ Allowed d n D := by
  constructor
  · rintro ⟨T,rfl,_,_,ht,h⟩
    exact necessity ht hd h
  rintro ⟨hn,h⟩
  by_cases hD : D=0
  · subst D;exact realize_zero hd hn
  rcases h with h|⟨rfl,hh⟩|h
  · contradiction
  · obtain ⟨T,hc,_,ht,hp,ha,hl⟩ := Free.coefficients hd (by omega) le_rfl hh
    exact ⟨T,hc,ht,hp,ha,hl⟩
  exact realize hd (Nat.pos_of_ne_zero hD) h

theorem infinity_iff (hd : 1≤d) :
    (∃ T : Finset Point, T.card=n ∧ RealModel.RealTemplate T ∧
      (∀ w∈T,0<w.2.re) ∧ Admissible T ∧ Diverges T d) ↔ d+2≤n := by
  refine ⟨?_,realize_infinity hd⟩
  rintro ⟨T,rfl,_,_,ht,h⟩
  obtain ⟨s,b,hs,hb⟩ := ((divergence_iff ht.external hd).mp h).2
  have := hb.card_minimum ht
  omega


end Toric

end ComplexGap

end Directions.Critical
