module

public import Directions.Rotation.Kinetic27Pivot

/-!
# A finite atomless slice from vertical increments
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {ρ : Measure Plane} [IsFiniteMeasure ρ] {s d a C R x y : ℝ} {b : ℝ → ℝ}
    {F : ℝ → ℝ} {γ : Measure ℝ}

theorem vertical_Ioc (ρ : Measure Plane) [IsFiniteMeasure ρ] (s a : ℝ)
    (hx : x ≤ y) (h : ℝ) :
    vertical ρ s a (Ioc x y) h = vertical ρ s a (Iic y) h - vertical ρ s a (Iic x) h := by
  rw [vertical,vertical,vertical,lineCDF_Ioc hx,lineCDF,lineCDF,sub_div]

theorem cdf_continuous_of_thin (ht : ThinWindows ρ s a)
    (hf : ∀ x, Tendsto (vertical ρ s a (Iic x)) (𝓝[≠] 0) (𝓝 (F x))) :
    Continuous F := by
  have hm : Monotone F := fun _ _ h => le_of_tendsto_of_tendsto (hf _) (hf _)
    (Eventually.of_forall (vertical_mono _ _ _ (Iic_subset_Iic.mpr h)))
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε he
  obtain ⟨u,v,hu,hv,h⟩ := ht.vertical x (half_pos he)
  have h₁ : F v - F u ≤ ε/2 := by
    apply le_of_tendsto ((hf v).sub (hf u))
    filter_upwards [h] with t hh
    rwa [← vertical_Ioc _ _ _ (hu.trans hv).le]
  refine ⟨min (x-u) ((v:ℝ)-x),lt_min (sub_pos.mpr hu) (sub_pos.mpr hv),?_⟩
  intro y hy
  rw [Real.dist_eq,lt_min_iff,abs_lt,abs_lt] at hy
  have h₂ := hm (show (u:ℝ) ≤ y by linarith only [hy.1.1])
  have h₃ := hm (show y ≤ (v:ℝ) by linarith only [hy.2.2])
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [h₁,h₂,h₃,hm hu.le,hm hv.le,he]

theorem vertical_full (hp : HorizontalBound ρ R) (hx : R ≤ x) :
    vertical ρ s a (Iic x) = vertical ρ s a univ := by
  apply vertical_eq_ae _ measurableSet_Iic MeasurableSet.univ
  filter_upwards [hp] with p h
  exact iff_of_true (((abs_le.mp h).2).trans hx : p.1 ≤ x) (mem_univ _)

theorem vertical_empty (hp : HorizontalBound ρ R) (hx : x < -R) :
    vertical ρ s a (Iic x) = fun _ => 0 := by
  have he : vertical ρ s a (Iic x) = vertical ρ s a ∅ := by
    apply vertical_eq_ae _ measurableSet_Iic MeasurableSet.empty
    filter_upwards [hp] with p h
    exact iff_of_false ((hx.trans_le (abs_le.mp h).1).not_ge : ¬p.1 ≤ x) (notMem_empty _)
  rw [he]
  ext h
  simp [vertical]

theorem vertical_slice (hp : HorizontalBound ρ R)
    (hf : ∀ x, Tendsto (vertical ρ s a (Iic x)) (𝓝[≠] 0) (𝓝 (F x))) (hc : Continuous F) :
    ∃ γ : Measure ℝ, IsFiniteMeasure γ ∧ NullSingletonClass γ ∧ OrdinarySlice ρ s a γ := by
  have hn (x : ℝ) : 0 ≤ F x :=
    ge_of_tendsto (hf x) (Eventually.of_forall (vertical_pos _ _ _ _))
  have hm : Monotone F := fun _ _ h => le_of_tendsto_of_tendsto (hf _) (hf _)
    (Eventually.of_forall (vertical_mono _ _ _ (Iic_subset_Iic.mpr h)))
  let G : StieltjesFunction ℝ := ⟨F,hm,fun _ => hc.continuousWithinAt⟩
  have hbot : Tendsto G atBot (𝓝 0) := by
    apply EventuallyEq.tendsto
    filter_upwards [eventually_lt_atBot (-R)] with x hx
    exact tendsto_nhds_unique (hf x) (by rw [vertical_empty hp hx]; exact tendsto_const_nhds)
  have htop : Tendsto G atTop (𝓝 (F R)) := by
    apply EventuallyEq.tendsto
    filter_upwards [eventually_ge_atTop R] with x hx
    exact tendsto_nhds_unique (hf x) (by
      rw [vertical_full hp hx,← vertical_full hp (le_refl R)]; exact hf _)
  let γ := G.measure
  have hγ : IsFiniteMeasure γ := G.isFiniteMeasure hbot htop
  have he : lineCDF γ = F := by
    funext x
    rw [lineCDF,Measure.real,show γ = _ from rfl,G.measure_Iic hbot,sub_zero,
      ENNReal.toReal_ofReal (show 0 ≤ G x from hn x)]
    rfl
  refine ⟨γ,hγ,atomless_of_cdf (he.symm ▸ hc),?_⟩
  have hu : Tendsto (vertical ρ s a univ) (𝓝[≠] 0) (𝓝 (mass γ)) := by
    have hu' : mass γ = F R := by
      rw [mass,Measure.real,show γ = _ from rfl,G.measure_univ hbot htop,sub_zero,
        ENNReal.toReal_ofReal (hn R)]
    rw [hu',← vertical_full hp (le_refl R)]
    exact hf _
  intro X hx
  rw [density_along hx.meas]
  change Tendsto (vertical ρ s a X) _ _
  rcases hx with rfl|⟨x,y,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
  · exact hu
  · rcases le_or_gt (x:ℝ) y with h|h
    · rw [lineCDF_Ioc h,he]
      exact ((hf y).sub (hf x)).congr'
        (Eventually.of_forall fun t => (vertical_Ioc _ _ _ h t).symm)
    rw [Ioc_eq_empty_of_le h.le,measureReal_empty]
    unfold vertical
    simpa only [measureReal_empty,zero_div] using
      (tendsto_const_nhds (α := ℝ) (x := (0:ℝ)) (f := 𝓝[≠] (0:ℝ)))
  · change Tendsto _ _ (𝓝 (lineCDF γ x))
    rw [he]
    exact hf _
  rw [upper_tail_eq,he]
  apply (hu.sub (hf x)).congr'
  filter_upwards with t
  dsimp [vertical]
  rw [upper_tail_eq,mass,lineCDF,sub_div]


theorem moving_slice (hd : HasDerivAt b d s) (ha : RowDerivatives ρ b s)
    (hp : HorizontalBound ρ R) (ht : ThinWindows ρ s (b s)) :
    ∃ γ : Measure ℝ, IsFiniteMeasure γ ∧ NullSingletonClass γ ∧ OrdinarySlice ρ s (b s) γ := by
  choose F hf using fun x => limit_of_relative (fun _ => cdf_relative hd ha hp ht x)
  exact vertical_slice hp hf (cdf_continuous_of_thin ht hf)

theorem Twins.positive (h : Twins ρ s a) (hγ : OrdinarySlice ρ s a γ)
    [IsFiniteMeasure γ] : 0 < mass γ := by
  obtain ⟨u,v,m,huv,hm,ht⟩ := h
  have hx : Horizon (Iic (u:ℝ)) := .inr (.inr (.inl ⟨u,rfl⟩))
  have hl := ge_of_tendsto (bandMass_limit (hγ _ hx)) (ht.mono (fun _ h => h.1))
  exact (hm.trans_le hl).trans_le (measureReal_mono (subset_univ _))

end Directions.Kinetic
