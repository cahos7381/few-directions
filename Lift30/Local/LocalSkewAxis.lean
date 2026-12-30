/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalSteps
public import Lift30.Local.LocalCover
public import Lift30.Local.LocalSpaceLift

/-!
# An extension of the two rank axes by a cocycle of homeomorphisms
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift

open Average Rank

variable {Ω G Z : Type} [MeasurableSpace Ω] [MeasurableSpace G] [TopologicalSpace G]
    [PolishSpace G] [BorelSpace G] [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Flow Ω} {g : Ω → G}

theorem skew_cover (hs : F.Stationary μ) (hg : Measurable g)
    (hi : ∀ k ω, g (F.space.move k ω) = g ω)
    {f u : G → Z → Z} (hf : Continuous (uncurry f)) (hu : Measurable (uncurry u))
    (hfu : ∀ a, LeftInverse (f a) (u a)) (huf : ∀ a, LeftInverse (u a) (f a)) :
    ∃ (L : Flow (Ω × Z)) (ν : ProbabilityMeasure (Ω × Z)),
      LocalCover F L μ (ν : Measure (Ω × Z)) ∧ MeasurePreserving Prod.fst (ν : Measure (Ω × Z)) μ ∧
      L.time.pos = skewStep F.time.pos (f ∘ g) ∧ L.space = spaceLift F Z := by
  let A := skewStep F.time.pos (f ∘ g)
  let B := skewStep F.time.neg (u ∘ g ∘ F.time.neg)
  have hB : Measurable B := by
    refine measurable_skewStep (hs.time (-1)).measurable ?_
    exact hu.comp (((hg.comp (hs.time (-1)).measurable).comp measurable_fst).prodMk measurable_snd)
  have hAB : LeftInverse A B := by
    intro p
    exact Prod.ext (F.time.inverse' _) (hfu _ _)
  have hBA : LeftInverse B A := by
    intro p
    simp only [A,B,skewStep,comp_apply]
    rw [F.time.inverse _,huf _ _,Prod.mk.eta]
  let T := stepAxis hBA hAB
  have hT : T.pos = A := stepAxis_pos hBA hAB
  have hw : T.Commutes (spaceLift F Z) := by
    apply axis_commutes_pos
    rw [hT]
    intro p
    exact Prod.ext (F.comm 1 1 p.1) (by
      change f (g (F.space.move 1 p.1)) p.2 = f (g p.1) p.2
      rw [hi])
  have ht (j : ℤ) (p : Ω × Z) : (T.move j p).1 = F.time.move j p.1 :=
    axis_semiconj (U:=T) (V:=F.time) (p:=Prod.fst) (by rw [hT];intro p;rfl) j p
  let L := rankExtension F T (spaceLift F Z) hw ht (fun _ _ => rfl)
  have hL : RankCover F L := ⟨ht,fun _ _ => rfl,fun _ => rfl⟩
  obtain ⟨ν,hν,hA,hR⟩ := flag_stationary_extension (hs.time 1) (hs.time (-1))
    F.time.inverse F.time.inverse' (hs.space 1) (F.comm 1 1).symm hg
    (Eventually.of_forall (hi 1)) hf
  refine ⟨L,ν,hL.cover hs hν.quasiMeasurePreserving ?_ ?_,hν,hT,rfl⟩
  · apply axis_preserving_pos
    · change MeasurePreserving T.pos _ _
      rw [hT]
      exact hA
    change Measurable T.neg
    rw [show T.neg = B from stepAxis_neg hBA hAB]
    exact hB
  exact axis_preserving_pos hR (((hs.space (-1)).measurable.comp measurable_fst).prodMk
    measurable_snd)

end Directions.BandGap.Lift
