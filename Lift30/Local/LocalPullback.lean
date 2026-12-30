module

public import Lift30.Local.LocalCompact

/-!
# Pulling a compact off-diagonal test back to exchange coordinates

The dilation need only be continuous off the conjugate diagonal. The
inverse shear on the support controls both crossing rank coordinates.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {v w : X → ℝ} {D : X → Z → Z}
    {G : ((ℝ × ℝ) × X) × Z → ℝ≥0}

def crossingCoords (v w : X → ℝ) (p : (ℝ × ℝ) × X) : (ℝ × ℝ) × X :=
  ((p.1.1-pairTime v w p*v p.2,pairTime v w p),p.2)

def markedMap (v w : X → ℝ) (D : X → Z → Z)
    (p : ((ℝ × ℝ) × X) × Z) : ((ℝ × ℝ) × X) × Z :=
  (pairMap v w p.1,D p.1.2 p.2)

omit [TopologicalSpace X] in
theorem crossingCoords_pairMap {p : (ℝ × ℝ) × X} (h : v p.2 ≠ w p.2) :
    crossingCoords v w (pairMap v w p) = p := by
  simp only [crossingCoords,pairTime,pairMap,crossingTime_initialRanks h]
  simp [initialRanks]

theorem continuous_pairMap (hv : Continuous v) (hw : Continuous w) :
    Continuous (pairMap v w) :=
  ((continuous_fst.fst.add (continuous_fst.snd.mul (hv.comp continuous_snd))).prodMk
    (continuous_fst.fst.add (continuous_fst.snd.mul (hw.comp continuous_snd)))).prodMk
    continuous_snd

theorem continuousAt_crossingCoords (hv : Continuous v) (hw : Continuous w)
    {p : (ℝ × ℝ) × X} (h : v p.2 ≠ w p.2) : ContinuousAt (crossingCoords v w) p := by
  have ht : ContinuousAt (pairTime v w) p :=
    (continuous_fst.snd.sub continuous_fst.fst).continuousAt.div
      ((hw.sub hv).comp continuous_snd).continuousAt (sub_ne_zero.mpr h.symm)
  exact ((continuous_fst.fst.continuousAt.sub
    (ht.mul (hv.comp continuous_snd).continuousAt)).prodMk ht).prodMk continuous_snd.continuousAt

theorem continuous_pullback [T2Space X] (hv : Continuous v) (hw : Continuous w)
    (hg : Continuous G) (hs : HasCompactSupport G)
    (hD : ∀ p ∈ tsupport G, ∀ z : Z, ContinuousAt (Function.uncurry D) (p.1.2,z)) :
    Continuous (G ∘ markedMap v w D) := by
  have hc : IsCompact (tsupport G) := hs
  have hpair : Continuous (fun p : ((ℝ × ℝ) × X) × Z => pairMap v w p.1) :=
    (continuous_pairMap hv hw).comp continuous_fst
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : pairMap v w p.1 ∈ Prod.fst '' tsupport G
  · obtain ⟨q,hq,he⟩ := hp
    have hdz : ContinuousAt (Function.uncurry D) (p.1.2,p.2) := by
      have hh := hD q hq p.2
      rw [he] at hh
      exact hh
    have hdz' : ContinuousAt (fun z : ((ℝ × ℝ) × X) × Z => D z.1.2 z.2) p :=
      hdz.comp (f := fun z : ((ℝ × ℝ) × X) × Z => (z.1.2,z.2))
        ((continuous_fst.snd.prodMk continuous_snd).continuousAt)
    have hm : ContinuousAt (markedMap v w D) p := hpair.continuousAt.prodMk hdz'
    exact hg.continuousAt.comp hm
  have hnear := hpair.continuousAt.eventually_mem
    ((hc.image continuous_fst).isClosed.isOpen_compl.mem_nhds
      (show pairMap v w p.1 ∈ (Prod.fst '' tsupport G)ᶜ from hp))
  apply (continuousAt_const (y := (0:ℝ≥0))).congr_of_eventuallyEq
  filter_upwards [hnear] with q hq
  by_contra hn
  exact hq (mem_image_of_mem Prod.fst
    (subset_tsupport G (show markedMap v w D q ∈ Function.support G from hn)))

theorem compact_pullback [T2Space X] [T2Space Z] [CompactSpace Z]
    (hv : Continuous v) (hw : Continuous w) (hs : HasCompactSupport G)
    (hne : ∀ p ∈ tsupport G, v p.1.2 ≠ w p.1.2) :
    HasCompactSupport (G ∘ markedMap v w D) := by
  have hc : IsCompact (tsupport G) := hs
  have hi : ContinuousOn (crossingCoords v w) (Prod.fst '' tsupport G) := by
    rintro _ ⟨p,hp,rfl⟩
    exact (continuousAt_crossingCoords hv hw (hne p hp)).continuousWithinAt
  have hK := (hc.image continuous_fst).image_of_continuousOn hi
  apply HasCompactSupport.of_support_subset_isCompact (hK.prod isCompact_univ)
  intro p hp
  have hh : markedMap v w D p ∈ tsupport G := subset_tsupport _ hp
  exact ⟨⟨_,mem_image_of_mem Prod.fst hh,
    crossingCoords_pairMap (p := p.1) (hne (markedMap v w D p) hh)⟩,mem_univ _⟩

end Directions.BandGap.Lift
