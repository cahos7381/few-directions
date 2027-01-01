/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeRealDistinct
public import Facets31.Independent.FreeList

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

/-! Exact range of transverse ranks at d+1 off-line points. Every
value occurs even when all unoriented chords have distinct slopes. -/

open RealModel

theorem realize_distinct {d r : ℕ} (hr : 0<r) (hd : r<d) :
    ∃ (T : Finset Point) (p z : Point) (q : Fin d → ℂ),
      T.card=d+1 ∧ RealTemplate T ∧ (∀ w∈T, 0<w.2.re) ∧
      Full T p z q ∧ ¬Fibres.Flat T ∧ rank T p z q=r ∧
      Set.InjOn Prod.snd (T:Set Point) ∧ GeneralPosition T ∧
      (directions T).card=(d+1).choose 2 := by
  obtain ⟨P⟩ := parameters hr hd
  refine ⟨P.scene,Parameters.origin,P.point P.base,P.q,P.card,P.real,P.pos,P.full,
    P.nonflat hr,P.rank_eq,?_,?_,P.distinct⟩
  · exact fun _ hx _ hy he => by_contra fun hn => P.height_distinct hx hy hn he
  exact fun _ hx _ hy _ hz => P.general_position hx hy hz

theorem realize_iff {d r : ℕ} :
    (∃ (T : Finset Point) (p z : Point) (q : Fin d → ℂ),
      T.card=d+1 ∧ Full T p z q ∧ ¬Fibres.Flat T ∧ rank T p z q=r) ↔
      0<r ∧ r<d := by
  constructor
  · rintro ⟨T,p,z,q,hc,hf,hn,rfl⟩
    have hh := rank_le hf.toAxes.toBase hc q
    have hp := hf.toAxes.positive hn
    omega
  rintro ⟨hr,hd⟩
  obtain ⟨T,p,z,q,hc,_,_,hf,hn,he⟩ := realize hr hd
  exact ⟨T,p,z,q,hc,hf,hn,he⟩

theorem cartesian_lift {T : Finset Point} (ht : RealTemplate T) :
    ∃ U : Finset (ℝ × ℝ), liftTemplate U=T := by
  refine ⟨T.image (fun p => (p.1.re,p.2.re)),?_⟩
  rw [liftTemplate,image_image]
  refine (image_congr (g:=id) ?_).trans image_id
  intro x hx
  exact Prod.ext (Complex.ext rfl (ht x hx).1.symm) (Complex.ext rfl (ht x hx).2.symm)

theorem realize_cartesian {d r : ℕ} (hr : 0<r) (hd : r<d) :
    ∃ U : Finset (ℝ × ℝ), U.card=d+1 ∧ (∀ w∈U, 0<w.2) ∧
      (Cartesian.slopes U).card=(d+1).choose 2 ∧
      (∃ (p z : Point) (q : Fin d → ℂ), Full (liftTemplate U) p z q ∧
        ¬Fibres.Flat (liftTemplate U) ∧ rank (liftTemplate U) p z q=r) ∧
      ∀ mark : ℕ → Bool,
        Tendsto (fun k : ℕ => value d k (Cartesian.leastExcess U k (mark k)))
          atTop (nhds (cost d r)) := by
  obtain ⟨T,p,z,q,hc,ht,hp,hf,hn,he,_,_,hs⟩ := realize_distinct hr hd
  obtain ⟨U,rfl⟩ := cartesian_lift ht
  have hU := hc
  rw [liftTemplate,card_image_of_injective _ liftPoint_injective] at hU
  rw [Cartesian.slopes_card] at hs
  refine ⟨U,hU,fun w hw => hp _ (mem_image_of_mem _ hw),hs,⟨p,z,q,hf,hn,he⟩,fun mark => ?_⟩
  simp_rw [Cartesian.least_eq,←he]
  exact hf.limit hn mark

theorem spectrum_iff {d : ℕ} {c : ℝ} (mark : ℕ → Bool) :
    (∃ (U : Finset (ℝ × ℝ)) (p z : Point) (q : Fin d → ℂ),
      U.card=d+1 ∧ (∀ w∈U, 0<w.2) ∧ (Cartesian.slopes U).card=(d+1).choose 2 ∧
      Full (liftTemplate U) p z q ∧ ¬Fibres.Flat (liftTemplate U) ∧
      Tendsto (fun k : ℕ => value d k (Cartesian.leastExcess U k (mark k))) atTop (nhds c)) ↔
    ∃ r : ℕ, 0<r ∧ r<d ∧ c=cost d r := by
  constructor
  · rintro ⟨U,p,z,q,hc,_,_,hf,hn,hl⟩
    have hh : (liftTemplate U).card=d+1 := by
      rw [liftTemplate,card_image_of_injective _ liftPoint_injective,hc]
    have hr := (realize_iff (d:=d) (r:=rank (liftTemplate U) p z q)).mp
      ⟨_,_,_,_,hh,hf,hn,rfl⟩
    simp_rw [Cartesian.least_eq] at hl
    exact ⟨_,hr.1,hr.2,tendsto_nhds_unique hl (hf.limit hn mark)⟩
  rintro ⟨r,hr,hd,rfl⟩
  obtain ⟨U,hc,hp,hs,⟨p,z,q,hf,hn,_⟩,hl⟩ := realize_cartesian hr hd
  exact ⟨U,p,z,q,hc,hp,hs,hf,hn,hl mark⟩

end Directions.Critical.ComplexGap.Levels.Free
