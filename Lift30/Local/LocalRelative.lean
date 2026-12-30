module

public import Lift30.Local.LocalAnnulus
/-!
# Relative clock increments in a moving projective chart

A change of chart may multiply all clock increments by an unbounded
random factor. Relative step control in window density still suffices
for arbitrary sample-dependent dilations.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {ι E Z : Type*} [NormedAddCommGroup E] [MetricSpace Z]
    {l : Filter ι} {N : ι → ℕ} {R : ℕ} {S : ℤ → E}
    {η : E → Z} {pole : Z}

theorem compact_relative_modulus (hc : Continuous η) (hlim : Tendsto η (cocompact E) (𝓝 pole))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : E, dist y x ≤ δ*‖x‖ → dist (η y) (η x) < ε := by
  obtain ⟨K,hK,he⟩ := Filter.mem_cocompact.mp
    (Metric.tendsto_nhds.mp hlim (ε/2) (half_pos hε))
  obtain ⟨B,hB,hb⟩ := hK.isBounded.exists_pos_norm_le
  have hfar (x : E) (hx : B < ‖x‖) : dist (η x) pole < ε/2 :=
    he (show x ∈ Kᶜ from fun h => hx.not_ge (hb x h))
  obtain ⟨a,ha,hmod⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_tendsto_cocompact hlim) ε hε
  let δ := min (1/2) (a/(3*B))
  refine ⟨δ,by unfold δ; positivity,fun x y h => ?_⟩
  rcases lt_or_ge ‖x‖ (3*B) with hnear|hlarge
  · apply hmod
    calc
      _ ≤ a/(3*B)*‖x‖ := h.trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
      _ < a/(3*B)*(3*B) := mul_lt_mul_of_pos_left hnear (by positivity)
      _ = a := div_mul_cancel₀ _ (by positivity)
  have hhalf : dist y x ≤ (1/2)*‖x‖ := h.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have hx : B < ‖x‖ := by linarith only [hlarge,hB]
  have hy : B < ‖y‖ := by
    have he' := dist_triangle x y 0
    rw [dist_zero_right,dist_zero_right,dist_comm x y] at he'
    linarith only [he',hhalf,hlarge,hB]
  apply lt_of_le_of_lt (dist_triangle _ pole _)
  rw [dist_comm pole]
  linarith only [hfar x hx,hfar y hy]

def relativeBad (S : ℤ → E) (δ : ℝ) (i : ℤ) : ℝ :=
  if stepSize S i ≤ δ*‖S i‖ then 0 else 1

def RelativeClock (l : Filter ι) (N : ι → ℕ) (S : ℤ → E) : Prop :=
  ∀ (R : ℕ) (δ : ℝ), 0 < δ →
    Tendsto (fun n => axisMean R (N n) (relativeBad S δ)) l (𝓝 0)

theorem RelativeClock.comp {κ : Type*} {l' : Filter κ} {s : κ → ι}
    (h : RelativeClock l N S) (hs : Tendsto s l' l) :
    RelativeClock l' (N ∘ s) S :=
  fun R δ hδ => (h R δ hδ).comp hs

theorem SlowFamily.of_bad_steps {w : ι → ℤ → ℤ → ℝ} (ht : Tendsto N l atTop)
    {B : ℝ} (hb : 0 < B) (hw : ∀ n i j, |w n i j| ≤ B)
    (h : ∀ ε : ℝ, 0 < ε → ∃ u : ι → ℤ → ℝ,
      Tendsto (fun n => axisMean R (N n) (u n)) l (𝓝 0) ∧
      ∀ᶠ n in l, ∀ i j, |w n (i+1) j-w n i j| ≤ ε+(B+B)*u n i) :
    SlowFamily l N R w := by
  let y (n : ι) (i j : ℤ) := |w n (i+1) j-w n i j|
  let v (n : ι) (i : ℤ) := ⨆ j, y n i j
  have hv (n : ι) (i j : ℤ) : y n i j ≤ v n i :=
    le_ciSup (f := y n i) ⟨B+B,by
      rintro _ ⟨t,rfl⟩
      exact (abs_sub _ _).trans (add_le_add (hw _ _ _) (hw _ _ _))⟩ j
  refine ⟨⟨B,hb,Eventually.of_forall hw⟩,⟨v,Eventually.of_forall hv,?_⟩⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let a := (ε/2)/(2*R+1)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨u,hu,he⟩ := h a ha
  have hh := hu.const_mul (B+B)
  rw [mul_zero] at hh
  filter_upwards [ht.eventually (eventually_gt_atTop 0),he,
    hh.eventually_lt_const (half_pos hε)] with n hn hpoint hsmall
  have hzero := axisMean_nonneg (f := v n)
    (fun i => (abs_nonneg _).trans (hv n i 0)) R (N n)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hzero]
  apply lt_of_le_of_lt (axisMean_affine R hn ha.le (h := u n) (B := B+B)
    (fun i => ciSup_le (hpoint i)))
  rw [show (2*(R:ℝ)+1)*a = ε/2 from mul_div_cancel₀ _ (by positivity)]
  linarith only [hsmall]

variable [NormedSpace ℝ E]

theorem RelativeClock.clock_grid_slow (h : RelativeClock l N S) (ht : Tendsto N l atTop)
    (D : ι → ℝ) (hc : Continuous η) (hlim : Tendsto η (cocompact E) (𝓝 pole))
    {ψ : (ℝ × ℝ) × Z → ℝ} (hψ : Continuous ψ) (hk : HasCompactSupport ψ) (R : ℕ) :
    SlowFamily l N R (clockWeight ψ η S N D) ∧
      SlowFamily l N R (fun n j i => clockWeight ψ η S N D n i j) := by
  obtain ⟨B,hB,hb⟩ := (hk.isCompact_range hψ).isBounded.exists_pos_norm_le
  let w := clockWeight ψ η S N D
  have hw (n : ι) (i j : ℤ) : |w n i j| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact hb _ (mem_range_self _)
  have ht' : Tendsto (fun k => (N k:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp ht
  have hs := (tendsto_const_nhds (x := (1:ℝ))).div_atTop ht'
  have hu := Metric.uniformContinuous_iff.mp (hk.uniformContinuous_of_continuous hψ)
  constructor
  · apply SlowFamily.of_bad_steps ht hB hw
    intro ε hε
    obtain ⟨δ,hδ,hmod⟩ := hu ε hε
    refine ⟨fun _ _ => 0,?_,?_⟩
    · simp only [axisMean,Finset.sum_const_zero,zero_div]
      exact tendsto_const_nhds
    filter_upwards [hs.eventually_lt_const hδ] with n hn
    intro i j
    rw [mul_zero,add_zero,← Real.dist_eq]
    apply le_of_lt
    apply hmod
    simp only [Prod.dist_eq,rank_unit_distance,dist_self,max_lt_iff]
    exact ⟨⟨hn,hδ⟩,hδ⟩
  apply SlowFamily.of_bad_steps ht hB (fun n j i => hw n i j)
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := hu ε hε
  obtain ⟨a,ha,hrel⟩ := compact_relative_modulus hc hlim hδ
  refine ⟨fun _ => relativeBad S a,h R a ha,?_⟩
  filter_upwards [hs.eventually_lt_const hδ] with n hn
  intro j i
  by_cases he : stepSize S j ≤ a*‖S j‖
  · rw [relativeBad,ite_eq_left he,mul_zero,add_zero,← Real.dist_eq]
    apply le_of_lt
    apply hmod
    simp only [Prod.dist_eq,rank_unit_distance,dist_self,max_lt_iff]
    refine ⟨⟨hδ,hn⟩,hrel _ _ ?_⟩
    rw [dist_smul₀,norm_smul,mul_left_comm a]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  rw [relativeBad,ite_eq_right he,mul_one]
  exact (abs_sub _ _).trans ((add_le_add (hw _ _ _) (hw _ _ _)).trans
    (le_add_of_nonneg_left hε.le))

theorem CenteredCells.relative_hats {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {m : ℤ → ℤ → X × X} {a : ℤ → ℤ → ℝ} {c : ℕ → X} {ν : Measure (X × X)}
    (h : CenteredCells c ν l N m a) (ht : Tendsto N l atTop)
    (D : ι → ℝ) (hc : Continuous η) (hlim : Tendsto η (cocompact E) (𝓝 pole))
    (hs : RelativeClock l N S) (ha : ∀ i j, |a i j| ≤ 1) (R : ℕ) :
    HatCancellation c ν l N R (gridMark N (fun n _ j => η ((D n)⁻¹ • S j))) m a := by
  intro n p ψ hψ hk
  obtain ⟨H,B,hB,hb,hg,ht'⟩ := h n p
  obtain ⟨hw,hw'⟩ := hs.clock_grid_slow ht D hc hlim hψ hk R
  refine hw.column_factor hw' ht zero_le_one (fun i j => ?_) hB hb (hg R) (ht' R)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha i j)).trans (pairHat_bound _ _ _ _)

end Directions.BandGap.Lift
