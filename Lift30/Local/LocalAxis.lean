module

public import Lift30.Local.LocalRiemann
/-!
# Appending a uniform spatial grid to a weak limit of clock marks
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {ι Z : Type*} [MetricSpace Z]
    {l : Filter ι} {N : ι → ℕ} {S : ι → ℤ → Z} {ψ : (ℝ × ℝ) × Z → ℝ}

def spatialIntegral (ψ : (ℝ × ℝ) × Z → ℝ) (p : ℝ × Z) : ℝ :=
  ∫ x, ψ ((x,p.1),p.2)

omit [MetricSpace Z] in
theorem spatialIntegral_zero {t : ℝ} {z : Z} (h : ∀ x, ψ ((x,t),z) = 0) :
    spatialIntegral ψ (t,z) = 0 := by simp only [spatialIntegral,h,integral_zero]

theorem spatialIntegral_compact (hk : HasCompactSupport ψ) :
    HasCompactSupport (spatialIntegral ψ) := by
  have hs : IsCompact (tsupport ψ) := hk
  apply HasCompactSupport.of_support_subset_isCompact
    (hs.image (continuous_fst.snd.prodMk continuous_snd))
  rintro ⟨t,z⟩ h
  by_contra h'
  apply h
  apply spatialIntegral_zero
  intro x
  by_contra hx
  exact h' ⟨((x,t),z),subset_tsupport _ hx,rfl⟩

theorem spatial_section_compact (hk : HasCompactSupport ψ) (t : ℝ) (z : Z) :
    HasCompactSupport (fun x => ψ ((x,t),z)) := by
  have hs : IsCompact (tsupport ψ) := hk
  apply HasCompactSupport.of_support_subset_isCompact (hs.image continuous_fst.fst)
  exact fun x h => ⟨((x,t),z),subset_tsupport _ h,rfl⟩

theorem spatial_section_continuous (hc : Continuous ψ) (t : ℝ) (z : Z) :
    Continuous (fun x => ψ ((x,t),z)) :=
  hc.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)

theorem spatialIntegral_continuous [LocallyCompactSpace Z]
    (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    Continuous (spatialIntegral ψ) := by
  have hs : IsCompact (tsupport ψ) := hk
  let K := (fun p : (ℝ × ℝ) × Z => p.1.1) '' tsupport ψ
  have hK : IsCompact K := hs.image continuous_fst.fst
  let f (p : ℝ × Z) (x : ℝ) := ψ ((x,p.1),p.2)
  have he : spatialIntegral ψ = (fun p => ∫ x in K, f p x) := by
    funext p
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    by_contra h
    exact hx ⟨((x,p.1),p.2),subset_tsupport _ h,rfl⟩
  rw [he]
  exact continuous_parametric_integral_of_continuous (f := f)
    (hc.comp ((continuous_snd.prodMk continuous_fst.fst).prodMk continuous_fst.snd)) hK

theorem grid_window_strict (hk : HasCompactSupport ψ) :
    ∃ R : ℕ, ∀ x t z, ψ ((x,t),z) ≠ 0 → |x| < R ∧ |t| < R := by
  have hs : IsCompact (tsupport ψ) := hk
  obtain ⟨A,hA⟩ := hs.bddAbove_image continuous_fst.fst.abs.continuousOn
  obtain ⟨B,hB⟩ := hs.bddAbove_image continuous_fst.snd.abs.continuousOn
  obtain ⟨R,hR⟩ := exists_nat_gt (max A B)
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hR
  refine ⟨R,fun x t z h => ?_⟩
  have hp : ((x,t),z) ∈ tsupport ψ := subset_tsupport ψ h
  exact ⟨(hA (mem_image_of_mem _ hp)).trans_lt ha,(hB (mem_image_of_mem _ hp)).trans_lt hb⟩

def axisSum (N : ι → ℕ) (S : ι → ℤ → Z) (k : ι) (φ : ℝ × Z → ℝ) : ℝ :=
  axisMean (N k) (N k) (fun j => φ ((j:ℝ)/N k,S k j))

theorem grid_axis_error (hc : Continuous ψ) (hk : HasCompactSupport ψ)
    (ht : Tendsto N l atTop) (S : ι → ℤ → Z) :
    Tendsto (fun k => gridSum N (fun n _ j => S n j) k ψ-
      axisSum N S k (spatialIntegral ψ)) l (𝓝 0) := by
  obtain ⟨R,hR⟩ := grid_window_strict hk
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := (ε/2)/(2*(R:ℝ)+1)^2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp (hk.uniformContinuous_of_continuous hc) η hη
  have ht' : Tendsto (fun k => (N k:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp ht
  filter_upwards [ht.eventually (eventually_gt_atTop 0),ht.eventually (eventually_ge_atTop R),
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht').eventually_lt_const hδ] with k hn hlarge hsmall
  let y (j : ℤ) := (j:ℝ)/N k
  let f (j : ℤ) (x : ℝ) := ψ ((x,y j),S k j)
  let err (j : ℤ) := axisMean (N k) (N k) (fun i => f j (y i))-(∫ x, f j x)
  have hs (j : ℤ) (hj : err j ≠ 0) : |y j| < R := by
    by_contra hh
    have hz (x : ℝ) : f j x = 0 := by
      by_contra hx
      exact hh (hR _ _ _ hx).2
    exact hj (by simp [err,axisMean,hz])
  have he (j : ℤ) : |err j| ≤ (2*R+1)*η := by
    have hwin (x : ℝ) (hx : f j x ≠ 0) : |x| < R := (hR _ _ _ hx).1
    unfold err
    rw [axisMean_restrict hn hlarge (fun i hi => hwin _ hi)]
    apply axisMean_integral_error (spatial_section_continuous hc _ _) hn hwin hη.le
    intro x x' hx
    rw [← Real.dist_eq]
    apply le_of_lt
    apply hmod
    simp only [Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨⟨hx.trans_lt hsmall,hδ⟩,hδ⟩
  have heq : gridSum N (fun n _ j => S n j) k ψ-axisSum N S k (spatialIntegral ψ) =
      axisMean R (N k) err := by
    rw [← axisMean_restrict hn hlarge hs,gridSum,squareMean_flip,squareMean_axis]
    unfold axisSum axisMean
    rw [← sub_div,← Finset.sum_sub_distrib]
    rfl
  rw [Real.dist_eq,sub_zero,heq]
  apply lt_of_le_of_lt (axisMean_abs_bound hn R (by positivity) he)
  rw [← mul_assoc,← sq,show (2*(R:ℝ)+1)^2*η = ε/2 from mul_div_cancel₀ _ (by positivity)]
  exact half_lt_self hε

variable [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] {L : ℝ → Measure Z}

def AxisLimit (l : Filter ι) (N : ι → ℕ) (S : ι → ℤ → Z) (L : ℝ → Measure Z) : Prop :=
  ∀ φ : ℝ × Z → ℝ, Continuous φ → HasCompactSupport φ → (∀ p, 0 ≤ φ p) →
    Tendsto (fun k => ENNReal.ofReal (axisSum N S k φ)) l
      (𝓝 (∫⁻ t, ∫⁻ z, ENNReal.ofReal (φ (t,z)) ∂L t))

theorem spatial_integral_swap (hL : EvalMeasurable L) (hl : ∀ t, L t univ ≤ 1)
    (hc : Continuous ψ) (hk : HasCompactSupport ψ) (hp : ∀ p, 0 ≤ ψ p) :
    (∫⁻ t, ∫⁻ z, ENNReal.ofReal (spatialIntegral ψ (t,z)) ∂L t) =
      ∫⁻ r, ∫⁻ z, ENNReal.ofReal (ψ (r,z)) ∂L r.2 ∂rankPlane := by
  have hfin (t : ℝ) := ne_top_of_le_ne_top ENNReal.one_ne_top (hl t)
  have hm := (hL.comp (measurable_snd (α := ℝ))).integral (fun r => hfin r.2)
    hc.measurable.ennreal_ofReal
  rw [rankPlane,lintegral_prod_symm _ hm.aemeasurable]
  apply lintegral_congr_ae
  refine ae_of_all _ (fun t => ?_)
  have : IsFiniteMeasure (L t) := ⟨lt_top_iff_ne_top.mpr (hfin t)⟩
  have he (z : Z) : ENNReal.ofReal (spatialIntegral ψ (t,z)) =
      ∫⁻ x, ENNReal.ofReal (ψ ((x,t),z)) :=
    ofReal_integral_eq_lintegral_ofReal
      ((spatial_section_continuous hc t z).integrable_of_hasCompactSupport
        (spatial_section_compact hk t z)) (ae_of_all _ (fun _ => hp _))
  simp_rw [he]
  have hg : Measurable (fun p : Z × ℝ => ENNReal.ofReal (ψ ((p.2,t),p.1))) :=
    hc.measurable.ennreal_ofReal.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
  exact lintegral_lintegral_swap (f := fun z x => ENNReal.ofReal (ψ ((x,t),z))) hg.aemeasurable

theorem AxisLimit.grid [LocallyCompactSpace Z] (h : AxisLimit l N S L) (ht : Tendsto N l atTop)
    (hL : EvalMeasurable L) (hl : ∀ t, L t univ ≤ 1) :
    GridLimit l N (fun n _ j => S n j) (fun r => L r.2) := by
  intro ψ hc hk hp
  have he := h (spatialIntegral ψ) (spatialIntegral_continuous hc hk)
    (spatialIntegral_compact hk) (fun p => integral_nonneg (fun _ => hp _))
  rw [spatial_integral_swap hL hl hc hk hp] at he
  exact ofReal_tendsto_of_sub (grid_axis_error hc hk ht S) he

end Directions.BandGap.Lift
