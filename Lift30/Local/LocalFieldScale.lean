/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalQuotient
public import Lift30.Ranks.RatioPlaces

/-!
# The local scale law for a general proper normed field
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {E Z : Type} [NormedField E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    {μ : Measure (ℝ × E)} [IsProbabilityMeasure μ]
    {r : CrossingRow} {q : r.Schedule} {c : ℕ → ℝ × E}
    {N : ℕ → ℕ} {B : ℕ → E} {V Y S : ℤ → E}
    {η : E → Z} {pole : Z} {H : Z → ℝ} {d : E → E → Z → Z}

omit [MeasurableSpace E] [BorelSpace E] [BorelSpace Z] in
theorem ClockAnnulus.live_quot {L : ℝ → Measure Z}
    (h : ClockAnnulus atTop N (fun n => ‖B n‖) S)
    (ht : Tendsto N atTop atTop) (hd : Tendsto (fun n => ‖B n‖) atTop atTop)
    (hη : Continuous η) (hu : IsOpen {z | 0 < H z}) (hp : ∀ x : E, x ≠ 0 → 0 < H (η x))
    (he : AxisLimit atTop N (clockQuot η B S) L) :
    ¬∀ᵐ t : ℝ, L t {z | 0 < H z} = 0 := by
  obtain ⟨R,C,c,hc,ha⟩ := h
  let K := {x : E | 1 ≤ ‖x‖} ∩ Metric.closedBall (0:E) C
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const continuous_norm)
  refine he.live ht hu (hk.image hη) ?_ (R := R) hc ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact hp x (norm_pos_iff.mp (zero_lt_one.trans_le hx.1))
  filter_upwards [ha,hd.eventually (eventually_gt_atTop 0)] with n hn hD
  obtain ⟨T,hsub,hcard,hm⟩ := hn
  refine ⟨T,hsub,hcard,fun i hi => ⟨(B n)⁻¹ * S i,?_,rfl⟩⟩
  obtain ⟨h₁,h₂⟩ := hm i hi
  have he' : ‖(B n)⁻¹ * S i‖ = ‖S i‖/‖B n‖ := by
    rw [norm_mul,norm_inv,div_eq_inv_mul]
  simp only [K,mem_inter_iff,mem_ofPred_eq,Metric.mem_closedBall,dist_zero_right,he']
  exact ⟨(one_le_div₀ hD).mpr h₁,(div_le_iff₀ hD).mpr h₂⟩

theorem ClockAnnulus.field_scale (ha : ClockAnnulus atTop N (fun n => ‖B n‖) S)
    (hc : DenseRange c) (ht : Tendsto N atTop atTop) (hn : ∀ n, 0 < N n)
    (hspeed : ∀ᵐ p ∂μ, |p.1| ≤ 1) (hd : Tendsto (fun n => ‖B n‖) atTop atTop)
    (hη : Continuous η) (hlim : Tendsto η (cocompact E) (𝓝 pole))
    (hH : Measurable H) (hu : IsOpen {z | 0 < H z}) (hp : ∀ x : E, x ≠ 0 → 0 < H (η x))
    (hm : ComparisonSample c μ atTop N r q V Y (fun _ => 0)) (hS : RelativeClock atTop N S)
    (hlink : ∀ i j, i ≠ j → Y i-Y j = (V i-V j)*S (r.label i j))
    (hx : AtomlessAxis μ) (hv : ∀ y : E, ∀ᵐ p ∂μ, p.2 ≠ y)
    (hD : Measurable (fun p : (E × E) × Z => d p.1.1 p.1.2 p.2))
    (hcont : ∀ V W, V ≠ W → ∀ z : Z,
      ContinuousAt (fun p : (E × E) × Z => d p.1.1 p.1.2 p.2) ((V,W),z))
    (hscale : ∀ V W, V ≠ W → ∀ z, H (d V W z) = dist V W*H z)
    (hmul : ∀ V W x, d V W (η x) = η ((W-V)*x)) : Tail.ScaleLaw μ := by
  have : Nonempty Z := ⟨η 0⟩
  obtain ⟨s,L,M,hs,hL,hl,hM,hmm,hclock,hpair⟩ := common_weak_subsequence ht hn
    (clockQuot η B S) (fun n i j => verticalQuot η B Y n (i,j))
  have hst := hs.tendsto_atTop
  have ht' := ht.comp hst
  have hd' : Tendsto (fun n => ‖(B ∘ s) n‖) atTop atTop := hd.comp hst
  have hgrid := hclock.grid ht' hL (fun t => (hl t).le)
  have hlive := (ha.comp hst).live_quot ht' hd' hη hu hp hclock
  have hr := (hm.row.comp hst).quot_hats ht' hd' (hη.uniformContinuous_of_tendsto_cocompact hlim)
    (fun R => (hm.vertical R).comp hst)
  have hq := (hm.cell.comp hst).quot_hats ht' (B ∘ s) hη hlim (hS.comp hst) q.occupied_bound
  have hrl := q.rankLimits_of_hats (M := Function.curry M)
    (Y := verticalQuot η (B ∘ s) Y) (S := clockQuot η (B ∘ s) S)
    hc ht' hspeed hL (fun t => (hl t).le) hM (fun x y => (hmm (x,y)).le) hpair hgrid hr hq
  refine ⟨hx,hv,Z,inferInstance,H,d,L,Function.curry M,?_⟩
  refine identity_of_rankLimits hx hv hH hL (fun t => (hl t).le) hlive hM
    (fun x y => (hmm (x,y)).le) hD hcont hscale hrl
    (q.match_tests (hm.drift.comp hst) ht' (fun n => hn (s n)) ?_)
  intro n p hne
  rw [verticalQuot,clockQuot,hmul]
  congr 1
  linear_combination -((B ∘ s) n)⁻¹ * hlink p.1 p.2 hne

end Directions.BandGap.Lift
