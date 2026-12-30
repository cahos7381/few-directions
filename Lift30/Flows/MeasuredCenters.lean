module

public import Lift30.Flows.RowCloud
public import Lift30.Flows.AnchorBoxes

/-! # Choosing six ordered centers in a diffuse velocity support -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
namespace Lift30.Row

theorem support_finset (ξ : Measure ℝ) [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (n : ℕ) : ∃ s : Finset ℝ, s.card = n ∧ ∀ x ∈ s, x ∈ ξ.support := by
  induction n with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨s,hs,hm⟩ := ih
    have h₁ : ∀ᵐ x ∂ξ, x ∈ ξ.support := Measure.support_mem_ae
    have h₂ : ∀ᵐ x ∂ξ, x ∉ s := measure_eq_zero_iff_ae_notMem.mp
      (s.finite_toSet.measure_zero ξ)
    obtain ⟨x,hx,hn⟩ := (h₁.and h₂).exists
    refine ⟨insert x s,by rw [card_insert_of_notMem hn,hs],?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact hx
    exact hm y hy

theorem centers_of_ordered {w : Fin 6 → ℝ} (hw : StrictMono w)
    (hb : ∀ i, |w i| ≤ 1) :
    ∃ h g, SixCenters h g w := by
  let h := (w 2+w 3)/2
  let d : Fin 6 × Fin 6 → ℝ := fun p => if p.1 = p.2 then 1 else |w p.1-w p.2|/4
  have hd (p : Fin 6 × Fin 6) : 0 < d p := by
    unfold d
    split
    · exact one_pos
    · rename_i hne
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (hw.injective.ne hne))) (by norm_num)
  obtain ⟨p,_,hp⟩ := exists_min_image univ d univ_nonempty
  have hg : d p ≤ 1 := by simpa [d] using hp (0,0) (mem_univ _)
  have hgap (i j : Fin 6) (hne : i ≠ j) : 4*d p ≤ |w i-w j| := by
    have hh : d p ≤ |w i-w j|/4 := by simpa [d,hne] using hp (i,j) (mem_univ _)
    linarith
  have hc : 4*d p ≤ w 3-w 2 := by
    have ha := hgap 3 2 (by decide)
    rwa [abs_of_pos (sub_pos.mpr (hw (show (2:Fin 6)<3 by decide)))] at ha
  have hh : |h| ≤ 1 := by
    obtain ⟨ha,hb'⟩ := abs_le.mp (hb 2)
    obtain ⟨hc',hd'⟩ := abs_le.mp (hb 3)
    rw [abs_le]
    unfold h
    constructor <;> linarith
  refine ⟨h,d p,⟨hh,hd p,hg⟩,hb,?_,?_,?_⟩
  · intro i j hij
    linarith only [hd p,hgap i j hij]
  · intro i hi
    have hl := hw.monotone (show i ≤ 2 by omega)
    unfold h
    linarith
  · intro i hi
    have hr := hw.monotone (show 3 ≤ i by omega)
    unfold h
    linarith

theorem measured_centers (ξ : Measure ℝ) [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hξ : Set.Icc (-1:ℝ) 1 ∈ ae ξ) :
    ∃ (w : Fin 6 → ℝ) (h g : ℝ), SixCenters h g w ∧ ∀ i, w i ∈ ξ.support := by
  obtain ⟨s,hs,hm⟩ := support_finset ξ 6
  let w : Fin 6 → ℝ := s.orderEmbOfFin hs
  have ha : ∀ i, w i ∈ ξ.support := fun i => hm _ (s.orderEmbOfFin_mem hs i)
  have hb : ∀ i, |w i| ≤ 1 := fun i =>
    abs_le.mpr (Measure.support_subset_of_isClosed isClosed_Icc hξ (ha i))
  obtain ⟨h,g,hh⟩ := centers_of_ordered (s.orderEmbOfFin hs).strictMono hb
  exact ⟨w,h,g,hh,ha⟩

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A compactly marked spatial row, with a continuous velocity readout. -/
structure Spatial (v : ℤ → ℝ) (Y : Type*) [MetricSpace Y] [MeasurableSpace Y] where
  mark : ℤ → Y
  p : C(Y,ℝ)
  μ : ProbabilityMeasure Y
  agrees : ∀ i, p (mark i) = v i
  law : RowLaw mark (μ:Measure Y)
  diffuse : NullSingletonClass ((μ:Measure Y).map p)
  bounded : Set.Icc (-1:ℝ) 1 ∈ ae ((μ:Measure Y).map p)

variable {v : ℤ → ℝ}

def Spatial.ξ (V : Spatial v Y) : Measure ℝ := (V.μ:Measure Y).map V.p

omit [CompactSpace Y] in
theorem Spatial.probability (V : Spatial v Y) : IsProbabilityMeasure V.ξ := by
  constructor
  rw [ξ,Measure.map_apply V.p.continuous.measurable MeasurableSet.univ]
  simp

def Spatial.bump (V : Spatial v Y) (w d : ℝ) : C(Y,ℝ) :=
  ⟨fun y => max 0 (1-|V.p y-w|/d),by fun_prop⟩

variable (V : Spatial v Y) {w d : ℝ}

theorem Spatial.bump_pos (hw : w ∈ V.ξ.support) (hd : 0 < d) :
    0 < ∫ y, V.bump w d y ∂(V.μ:Measure Y) := by
  let f := V.bump w d
  have hp : ∀ y, 0 ≤ f y := fun _ => le_max_left _ _
  apply (integral_pos_iff_support_of_nonneg hp
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
  have hv := (Measure.mem_support_iff_forall w).mp hw _ (Metric.ball_mem_nhds w hd)
  rw [ξ,Measure.map_apply V.p.continuous.measurable Metric.isOpen_ball.measurableSet] at hv
  apply hv.trans_le
  apply measure_mono
  intro y hy
  have hy' : |V.p y-w| < d := by simpa only [Set.mem_preimage,Metric.mem_ball,Real.dist_eq] using hy
  exact (lt_max_of_lt_right (sub_pos.mpr ((div_lt_one hd).mpr hy'))).ne'

omit [CompactSpace Y] [BorelSpace Y] in
theorem Spatial.bump_le (hd : 0 < d) (i : ℤ) : V.bump w d (V.mark i) ≤ 1 := by
  exact max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) hd.le))

omit [CompactSpace Y] [BorelSpace Y] in
theorem Spatial.bump_zero (hd : 0 < d) {i : ℤ} (h : ¬ |v i-w| ≤ d) :
    V.bump w d (V.mark i) = 0 := by
  change max 0 (1-|V.p (V.mark i)-w|/d) = 0
  rw [V.agrees]
  exact max_eq_left (sub_nonpos.mpr ((one_le_div hd).mpr (not_le.mp h).le))

end Lift30.Row
