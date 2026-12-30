module

public import Lift30.Flows.MeasuredInterval

/-! # A common positive density works for all six rectangles -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
namespace Lift30.Row

structure UniformBoxes (v u : ℤ → ℝ) (w : Fin 6 → ℝ) (h g ρ M : ℝ) : Prop where
  centers : SixCenters h g w
  density : 0 < ρ
  threshold : 0 ≤ M
  boxes : ∀ Z t, M < |t| → |Z| ≤ 8*|t| → RichBoxes v u w h g ρ Z t

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {v u : ℤ → ℝ} {h g ρ M Z t : ℝ} {w : Fin 6 → ℝ}

theorem Spatial.boxes (V : Spatial v Y) (hu : Trend u 1) :
    ∃ (w : Fin 6 → ℝ) (h g ρ M : ℝ), UniformBoxes v u w h g ρ M := by
  let _ := V.probability
  let _ : NullSingletonClass V.ξ := V.diffuse
  obtain ⟨w,h,g,hc,hw⟩ := measured_centers V.ξ V.bounded
  have hg := hc.scale.pos
  have hd : 0 < g^2/4096 := by positivity
  have hd' : g^2/4096 ≤ 1 := by linarith [hc.scale.square,hc.scale.small]
  have hb (i : Fin 6) : |anchorArc h (w i)| ≤ 13 :=
    NearArc.height hc.scale ⟨hc.bounded i,by rw [sub_self,abs_zero];positivity⟩
  choose r m hr hm hh using fun i =>
    V.rectangles hu (hw i) hd hd' (anchorArc h (w i)) (hb i)
  obtain ⟨a,_,ha⟩ := exists_min_image univ r univ_nonempty
  obtain ⟨b,_,hb'⟩ := exists_max_image univ m univ_nonempty
  refine ⟨w,h,g,r a,m b,hc,hr a,hm b,?_⟩
  intro Z t ht hZ
  choose F hF hbox using fun i => hh i Z t ((hb' i (mem_univ i)).trans_lt ht) hZ
  refine ⟨F,fun i => ⟨?_,hbox i⟩⟩
  exact (mul_le_mul_of_nonneg_right (ha i (mem_univ i)) (abs_nonneg t)).trans (hF i)

theorem UniformBoxes.centered (H : UniformBoxes v u w h g ρ M) (ht : M < t) :
    RichBoxes v u w h g ρ (-h*t) t := by
  apply H.boxes _ _ (ht.trans_le (le_abs_self _))
  rw [abs_mul,abs_neg]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith [H.centers.scale.center]

theorem UniformBoxes.window (H : UniformBoxes v u w h g ρ M) (ht : M < t) :
    RichBoxes v u w h g ρ 0 t ∧
      RichBoxes v u w h g ρ (0-h*(windowScale g*t)) (windowScale g*t) := by
  refine ⟨H.boxes _ _ (ht.trans_le (le_abs_self _)) (by rw [abs_zero];positivity),?_⟩
  rw [zero_sub,← neg_mul]
  apply H.centered
  exact ht.trans_le (le_mul_of_one_le_left (H.threshold.trans ht.le)
    H.centers.scale.windowScale_bounds.1)

end Lift30.Row
