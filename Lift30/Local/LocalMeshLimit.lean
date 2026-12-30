module

public import Lift30.Local.LocalMesh
/-!
# Compactness of discrete mark measures on an exhausting mesh
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {ι I X Z : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {ν : Measure X} [IsFiniteMeasureOnCompacts ν] {ψ : X × Z → ℝ}
    {N : ι → ℕ} {l : Filter ι} {z : ι → I → Z}

theorem graph_test_integrable (ν : Measure X) [IsFiniteMeasureOnCompacts ν]
    (hc : Continuous ψ) (hk : HasCompactSupport ψ)
    {f : X → Z} (hf : Measurable f) : Integrable (fun x => ψ (x,f x)) ν := by
  have hm : Measurable (fun x => ψ (x,f x)) := hc.measurable.comp (measurable_id.prodMk hf)
  have hs : IsCompact (tsupport ψ) := hk
  let K := Prod.fst '' tsupport ψ
  have hK : IsCompact K := hs.image continuous_fst
  have : IsFiniteMeasure (ν.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  obtain ⟨B,_,hb⟩ := (hk.isCompact_range hc).isBounded.exists_pos_norm_le
  have hi : IntegrableOn (fun x => ψ (x,f x)) K ν :=
    Integrable.of_bound hm.aestronglyMeasurable B
      (ae_of_all _ (fun x => hb _ (mem_range_self (x,f x))))
  apply hi.integrable_of_forall_notMem_eq_zero
  intro x hx
  by_contra h
  exact hx (mem_image_of_mem Prod.fst (subset_tsupport ψ h))

variable [ProperSpace X] [Nonempty X] [Countable I]

theorem RankMesh.test_error (m : RankMesh ν I) (ht : Tendsto N l atTop) (z : ι → I → Z)
    (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    Tendsto (fun n => m.meshSum (N n) (z n) ψ-
      (∫ x, ψ (x,z n (m.index (N n) x)) ∂ν)) l (𝓝 0) := by
  have hs : IsCompact (tsupport ψ) := hk
  let x₀ := Classical.arbitrary X
  obtain ⟨R,hR⟩ := (hs.image continuous_fst).isBounded.subset_closedBall x₀
  let K := Metric.closedBall x₀ (R+1)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hrad (x : X) (y : Z) (h : ψ (x,y) ≠ 0) : dist x x₀ ≤ R :=
    Metric.mem_closedBall.mp (hR (mem_image_of_mem Prod.fst (subset_tsupport _ h)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/(ν.real K+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp (hk.uniformContinuous_of_continuous hc) η hη
  have ht' : Tendsto (fun n => (N n:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp ht
  filter_upwards [ht.eventually (eventually_gt_atTop 0),ht.eventually (m.meshSum_integral hk),
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht').eventually_lt_const hδ] with n hn he hsmall
  let a (x : X) := m.site (N n) (m.index (N n) x)
  let f (x : X) := z n (m.index (N n) x)
  let g (x : X) := ψ (a x,f x)-ψ (x,f x)
  have hz (x : X) (hx : x ∉ K) : g x = 0 := by
    have h₁ : ψ (x,f x) = 0 := by
      by_contra h
      exact hx (Metric.mem_closedBall.mpr ((hrad _ _ h).trans (le_add_of_nonneg_right zero_le_one)))
    have h₂ : ψ (a x,f x) = 0 := by
      by_contra h
      have hdist : dist (a x) x ≤ 1 := (m.near _ hn x).trans
        (one_div_le_one_div_of_le zero_lt_one (show (1:ℝ) ≤ N n by exact_mod_cast hn) |>.trans
          (by norm_num))
      apply hx
      apply Metric.mem_closedBall.mpr
      calc
        _ ≤ dist x (a x)+dist (a x) x₀ := dist_triangle _ _ _
        _ ≤ 1+R := add_le_add ((dist_comm x (a x)).le.trans hdist) (hrad _ _ h)
        _ = _ := add_comm _ _
    exact sub_eq_zero.mpr (h₂.trans h₁.symm)
  have hbound (x : X) : ‖g x‖ ≤ η := by
    rw [Real.norm_eq_abs,show g x = _ from rfl,← Real.dist_eq]
    apply le_of_lt
    apply hmod
    rw [Prod.dist_eq,dist_self]
    exact max_lt ((m.near _ hn x).trans_lt hsmall) hδ
  have hfi := graph_test_integrable ν hc hk (m.measurable_step hn (z n))
  rw [Real.dist_eq,sub_zero,← (he (z n)).2,← integral_sub (he (z n)).1 hfi,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← Real.norm_eq_abs]
  apply lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top (fun x _ => hbound x))
  have heq : η*(ν.real K+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [hη,heq]

def RankMesh.Limit (m : RankMesh ν I) (l : Filter ι) (N : ι → ℕ) (z : ι → I → Z)
    (L : X → Measure Z) : Prop :=
  ∀ ψ : X × Z → ℝ, Continuous ψ → HasCompactSupport ψ → (∀ p, 0 ≤ ψ p) →
    Tendsto (fun n => ENNReal.ofReal (m.meshSum (N n) (z n) ψ)) l
      (𝓝 (∫⁻ x, ∫⁻ y, ENNReal.ofReal (ψ (x,y)) ∂L x ∂ν))

theorem RankMesh.of_graph (m : RankMesh ν I) (ht : Tendsto N l atTop) (hn : ∀ n, 0 < N n)
    {L : X → Measure Z} (h : GraphLimit ν l (fun n x => z n (m.index (N n) x)) L) :
    m.Limit l N z L := by
  intro ψ hc hk hp
  refine ofReal_tendsto_of_sub (m.test_error ht z hc hk) ?_
  refine (h ψ hc hk hp).congr' (Eventually.of_forall fun n => ?_)
  exact (ofReal_integral_eq_lintegral_ofReal
    (graph_test_integrable ν hc hk (m.measurable_step (hn n) (z n)))
    (ae_of_all _ (fun _ => hp _))).symm

theorem RankMesh.subsequence [CompactSpace Z] [Nonempty Z] (m : RankMesh ν I)
    (h : RankDensity ν) {N : ℕ → ℕ} (ht : Tendsto N atTop atTop)
    (hn : ∀ n, 0 < N n) (z : ℕ → I → Z) :
    ∃ (s : ℕ → ℕ) (L : X → Measure Z), StrictMono s ∧
      EvalMeasurable L ∧ (∀ x, L x univ = 1) ∧ m.Limit atTop (N ∘ s) (z ∘ s) L := by
  obtain ⟨s,L,hs,hL,hl,he⟩ := h.graph_subsequence (fun n => m.measurable_step (hn n) (z n))
  exact ⟨s,L,hs,hL,hl,m.of_graph (ht.comp hs.tendsto_atTop) (fun n => hn (s n)) he⟩

end Directions.BandGap.Lift
