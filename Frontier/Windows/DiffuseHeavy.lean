/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.DiffuseClass
public import Lift30.Flows.LawProperAxes

/-!
# Finite invariant sets of velocities with high upper density
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

open Directions.LatticeGap
open scoped ENNReal

variable (P : Flow Ω)

/-- The arbitrary spatial center makes the threshold exactly shift invariant. -/
def Heavy (ω : Ω) (K : ℕ) (i : ℤ) :=
  ∃ j : ℤ, ¬ ∀ᶠ n in atTop, K*(P.peers (P.space.move j ω) (i-j) n).card < n

def heavySpeeds (ω : Ω) (K : ℕ) : Set ℝ :=
  {x | ∃ i, P.Heavy ω K i ∧ P.speed ω i = x}

theorem heavy_spatial (ω : Ω) (K : ℕ) (a i : ℤ) :
    P.Heavy (P.space.move a ω) K i ↔ P.Heavy ω K (i+a) := by
  simp only [Heavy,←P.space.add]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j+a,by rwa [add_sub_add_right_eq_sub]⟩
  rintro ⟨j,hj⟩
  exact ⟨j-a,by rwa [sub_add_cancel,show i-(j-a) = i+a-j by omega]⟩

theorem heavy_eq {ω : Ω} {i j : ℤ} (h : P.speed ω i = P.speed ω j) (K : ℕ) :
    P.Heavy ω K i ↔ P.Heavy ω K j := by
  simp only [Heavy,peers,P.speed_spatial,sub_add_cancel,h]

variable {P} {ω : Ω} {K : ℕ} {i : ℤ}

theorem Heavy.mono (h : P.Heavy ω K i) {L : ℕ} (hl : K ≤ L) : P.Heavy ω L i := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j,fun ht => hj ?_⟩
  filter_upwards [ht] with n hn
  exact (Nat.mul_le_mul_right _ hl).trans_lt hn

theorem heavy_of_nonsparse (h : ¬P.Sparse ω i) : ∃ K, P.Heavy ω K i := by
  obtain ⟨K,hK⟩ := not_forall.mp h
  exact ⟨K,0,by rwa [sub_zero,P.space.zero]⟩

theorem Heavy.mass {ν : ProbabilityMeasure ℝ} (h : P.Heavy ω K i)
    (hr : ∀ j, Tendsto (rankLaw (P.speed (P.space.move j ω))) atTop (𝓝 ν)) :
    ((↑(4*K+1:ℕ):ℝ≥0∞))⁻¹ ≤ (ν : Measure ℝ) {P.speed ω i} := by
  by_contra! ha
  obtain ⟨j,hj⟩ := h
  apply hj
  filter_upwards [closed_card (hr j) (4*K) isClosed_singleton ha,
    eventually_gt_atTop 1] with n hn hN
  rw [ranks_card,show P.speed ω i = P.speed (P.space.move j ω) (i-j) by
    rw [P.speed_spatial,sub_add_cancel]] at hn
  change 4*K*(P.peers (P.space.move j ω) (i-j) n).card ≤ 2*n+1 at hn
  rw [mul_assoc] at hn
  omega

theorem finite_heavy {ν : ProbabilityMeasure ℝ}
    (hr : ∀ j, Tendsto (rankLaw (P.speed (P.space.move j ω))) atTop (𝓝 ν)) (K : ℕ) :
    (P.heavySpeeds ω K).Finite := by
  by_contra hh
  obtain ⟨A,hA,hc⟩ := Set.Infinite.exists_subset_card_eq hh (4*K+2)
  have he : ∑ _ ∈ A, ((↑(4*K+1:ℕ):ℝ≥0∞))⁻¹ ≤ ∑ x ∈ A, (ν : Measure ℝ) {x} := by
    apply sum_le_sum
    intro x hx
    obtain ⟨i,hi,rfl⟩ := hA hx
    exact hi.mass hr
  rw [sum_const,nsmul_eq_mul,hc,sum_measure_singleton,←div_eq_mul_inv] at he
  have ht := (ENNReal.div_le_iff (by positivity) (by finiteness)).mp (he.trans prob_le_one)
  rw [one_mul] at ht
  exact (show ¬4*K+2 ≤ 4*K+1 by omega) (by exact_mod_cast ht)

theorem Heavy.isolate (h : P.Heavy ω K i) (hf : (P.heavySpeeds ω K).Finite) :
    ∃ a b : ℚ, ∀ j, (P.Heavy ω K j ∧ (a:ℝ) < P.speed ω j ∧ P.speed ω j < b) ↔
      P.speed ω j = P.speed ω i := by
  have hx : (P.heavySpeeds ω K \ {P.speed ω i})ᶜ ∈ 𝓝 (P.speed ω i) :=
    hf.sdiff.isClosed.isOpen_compl.mem_nhds (fun h' => h'.2 rfl)
  obtain ⟨l,r,⟨hl,hr⟩,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp hx
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hl
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn hr
  refine ⟨a,b,fun j => ⟨fun ⟨hj,ha₁,hb₁⟩ => ?_,fun hj =>
    ⟨(P.heavy_eq hj K).mpr h,by rwa [hj],by rwa [hj]⟩⟩⟩
  by_contra hn
  exact he ⟨ha.trans ha₁,hb₁.trans hb'⟩ ⟨⟨j,hj,rfl⟩,hn⟩

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem Stationary.measurable_heavy (h : P.Stationary μ) (K : ℕ) (i : ℤ) :
    MeasurableSet {ω | P.Heavy ω K i} := by
  unfold Heavy
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  change MeasurableSet {x | ∀ᶠ n in atTop, K*(P.peers (P.space.move j x) (i-j) n).card < n}ᶜ
  apply MeasurableSet.compl
  simp only [eventually_atTop,Set.ofPred_exists,Set.ofPred_forall]
  exact .iUnion fun N => .iInter fun n => .iInter fun _ => measurableSet_lt
    (measurable_const.mul ((h.measurable_peers (i-j) n).comp (h.space j).measurable))
    measurable_const

variable [IsFiniteMeasure μ]

theorem Stationary.finite_heavy (h : P.Stationary μ) :
    ∀ᵐ ω ∂μ, ∀ K, (P.heavySpeeds ω K).Finite := by
  obtain ⟨η,hη⟩ := spatial_law h.space (h.measurable_speed 0)
  filter_upwards [ae_all_iff.mpr fun j =>
    (h.space j).quasiMeasurePreserving.ae hη.convergence] with ω hw
  apply Flow.finite_heavy (ν:=η ω)
  intro j
  rw [←hη.fixed j ω]
  exact (hw j).centered (fun i => by rw [P.speed_spatial _ i 0,zero_add])

end Flow

end Directions.BandGap.Lift.Rank.Wild
