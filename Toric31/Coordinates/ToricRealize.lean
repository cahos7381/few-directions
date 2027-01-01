/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Coordinates.ToricOne
public import Facets31.FreeRaised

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

theorem realize (hd : 1≤d) (hD : 0<D) (hn : d+2≤n) :
    ∃ T : Finset Point, T.card=n ∧ RealModel.RealTemplate T ∧
      (∀ w∈T,0<w.2.re) ∧ Admissible T ∧ Free.limitAt T d D := by
  obtain ⟨q,hi,hr,hp⟩ := Examples.independent d
  let i : Fin d := ⟨0,hd⟩
  let U := spike_factors q i D
  let m := n-U.card
  let T := Examples.template U m
  have hu : U.card≤d+1 :=
    (card_insert_le _ _).trans_eq (congrArg (·+1) (Examples.factors_card hi))
  have hm : 0<m := by unfold m;omega
  have he : U.card+m=n := by unfold m;omega
  have hc : T.card=n := (Examples.card U m).trans he
  obtain ⟨hR,hP⟩ := spike_real hr hp i D
  have hq : q i ∈ U := mem_insert_of_mem (Examples.factor_at _ _)
  have hqi := trans_infinite (hi.transcendental i)
  have ht : Admissible T := Examples.admissible hm (by omega) hP ⟨_,hq,hqi⟩
  refine ⟨T,hc,Examples.real hR m,Examples.pos hP m,ht,?_⟩
  let p := Examples.row 0
  let z := Examples.foot (q i)
  have hb : Base T p z :=
    ⟨ht.external,Examples.mem_row U hm,Examples.mem_foot hq m,
      fun hx => hqi.ne_one (inv_eq_one.mp hx.symm)⟩
  have ha : Coordinates (ratios T p) q 1 (spike i D) := by
    unfold T p
    rw [row_ratios U hm]
    exact spike_coordinates hi i D
  have hx := Strip.not_flat ht
  have hl := calibrated hb hx ha hd (by positivity : (0:ℝ)<D/d.factorial)
    (spike_growth i hD) (div_mul_cancel₀ _ (by positivity))
  have hz : rank T p z=1 := row_rank hb hx
  rwa [hz,Nat.totient_one,one_mul,one_mul] at hl

theorem realize_infinity (hd : 1≤d) (hn : d+2≤n) :
    ∃ T : Finset Point, T.card=n ∧ RealModel.RealTemplate T ∧
      (∀ w∈T,0<w.2.re) ∧ Admissible T ∧ Diverges T d := by
  obtain ⟨T,hc,hR,hp,ha,hl⟩ := real_example_iff (d+1) n true |>.mpr ⟨by omega,by omega⟩
  exact ⟨T,hc,hR,hp,ha,larger hl (Nat.lt_succ_self _)⟩


end Toric

end ComplexGap

end Directions.Critical
