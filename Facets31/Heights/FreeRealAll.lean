/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeRealProjection
public import Facets31.FreeLimit

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

/-! Real templates attaining every nonzero transverse rank with the
smallest possible number of points. All the heights are positive and
distinct, and any three distinct points are noncollinear. -/

open Fibres Label

def GeneralPosition (T : Finset Point) : Prop :=
  ∀ x∈T, ∀ y∈T, ∀ z∈T, x≠y → x≠z → y≠z → determinant x y z≠0

theorem realize_general {d r : ℕ} (hr : 0<r) (hd : r<d) :
    ∃ (T : Finset Point) (p z : Point) (q : Fin d → ℂ),
      T.card=d+1 ∧ RealModel.RealTemplate T ∧ (∀ w∈T, 0<w.2.re) ∧
      Full T p z q ∧ ¬Flat T ∧ rank T p z q=r ∧
      Set.InjOn Prod.snd (T:Set Point) ∧ GeneralPosition T := by
  obtain ⟨P⟩ := parameters hr hd
  refine ⟨P.scene,Parameters.origin,P.point P.base,P.q,P.card,P.real,P.pos,P.full,
    P.nonflat hr,P.rank_eq,?_,?_⟩
  · exact fun _ hx _ hy he => by_contra fun hn => P.height_distinct hx hy hn he
  exact fun _ hx _ hy _ hz => P.general_position hx hy hz

theorem realize {d r : ℕ} (hr : 0<r) (hd : r<d) :
    ∃ (T : Finset Point) (p z : Point) (q : Fin d → ℂ),
      T.card=d+1 ∧ RealModel.RealTemplate T ∧ (∀ w∈T, 0<w.2.re) ∧
      Full T p z q ∧ ¬Flat T ∧ rank T p z q=r := by
  obtain ⟨T,p,z,q,hc,ht,hp,hf,hn,he,_⟩ := realize_general hr hd
  exact ⟨T,p,z,q,hc,ht,hp,hf,hn,he⟩

theorem realize_limit {d r : ℕ} (hr : 0<r) (hd : r<d) :
    ∃ T : Finset Point, T.card=d+1 ∧ RealModel.RealTemplate T ∧
      (∀ w∈T, 0<w.2.re) ∧ Set.InjOn Prod.snd (T:Set Point) ∧ GeneralPosition T ∧
      ∀ mark : ℕ → Bool,
        Tendsto (fun k : ℕ => value d k (RealModel.leastExcess T k (mark k)))
          atTop (nhds (cost d r)) := by
  obtain ⟨T,p,z,q,hc,ht,hp,hf,hn,he,hi,hg⟩ := realize_general hr hd
  refine ⟨T,hc,ht,hp,hi,hg,fun mark => ?_⟩
  rw [←he]
  exact hf.real_limit hn ht mark

end Directions.Critical.ComplexGap.Levels.Free
