/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.DiffuseClass
public import Lift30.Flows.LabelFrequent

/-!
# Uniform sublinear multiplicity and infinitely many sparse classes
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

variable (P : Flow Ω)

def SmallPeers (ω : Ω) : Prop :=
  ∀ q : ℕ, ∀ᶠ n in atTop, ∀ i, P.Sparse ω i → (P.peers ω i n).card ≤ n/(q+1)

def Spread (ω : Ω) : Prop :=
  (∃ i, P.Sparse ω i) → ∀ H : Finset ℤ, ∃ i, P.Sparse ω i ∧
    ∀ j ∈ H, P.speed ω i ≠ P.speed ω j

def highPeers (q N : ℕ) (i : ℤ) : Set Ω :=
  {ω | P.Sparse ω i ∧ ∃ m ≥ N, m ≤ 2*(q+1)*(P.peers (P.space.move i ω) 0 m).card}

variable {P} {ω : Ω} {q n N : ℕ} {i j : ℤ}

theorem peaks (h : P.Sparse ω i) (hn : N ≤ n)
    (hh : n/(q+1) < (P.peers ω i n).card) :
    P.peers ω i n ⊆ Rank.badSet (P.highPeers q N) ω n := by
  intro j hj
  obtain ⟨hj,hji⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hj,(P.sparse_eq hji).mpr h,2*n,by omega,?_⟩
  have hle : (P.peers ω i n).card ≤ (P.peers (P.space.move j ω) 0 (2*n)).card := by
    refine card_le_card_of_injOn (fun k => k-j) ?_ sub_left_injective.injOn
    intro k hk
    obtain ⟨hk,hki⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨?_,by rw [P.speed_spatial,P.speed_spatial,sub_add_cancel,
      zero_add,hki,hji]⟩
    simp only [Tail.axis,mem_Icc] at hk hj ⊢
    omega
  have hu := (Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).mp hh
  rw [mul_comm] at hu
  rw [mul_assoc]
  exact Nat.mul_le_mul_left 2 (hu.le.trans (Nat.mul_le_mul_left _ hle))

open Lift30.Second

theorem SmallPeers.spread (h : P.SmallPeers ω)
    (hf : Frequent (fun i => {ω | P.Sparse ω i}) ω) : P.Spread ω := by
  intro he H
  obtain ⟨D,_,hD⟩ := hf he
  by_contra! hn
  obtain ⟨m,h₁,h₂,hm⟩ := ((h (D*H.card)).and
    (hD.and (eventually_gt_atTop 0))).exists
  let Z := H.filter (P.Sparse ω)
  let U := visits (fun i => {ω | P.Sparse ω i}) ω m 0
  have hs : U ⊆ Z.biUnion (fun i => P.peers ω i m) := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨j,hj,hj'⟩ := hn i hi'
    refine mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,(P.sparse_eq hj').mp hi'⟩,
      mem_filter.mpr ⟨?_,hj'⟩⟩
    simp only [interval,Tail.axis,mem_Icc] at hi ⊢
    omega
  let b := m/(D*H.card+1)
  have hb : U.card ≤ H.card*b := by
    apply (card_le_card hs).trans
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ Z, b := sum_le_sum fun i hi => h₁ _ (mem_filter.mp hi).2
      _ ≤ H.card*b := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right b (card_le_card (filter_subset ..))
  have hx : m ≤ D*(H.card*b) := (h₂ 0 (by rw [Tail.axis,mem_Icc];omega)).trans (Nat.mul_le_mul_left _ hb)
  have hz : (D*H.card+1)*b ≤ m := Nat.mul_div_le m _
  rw [add_mul,one_mul] at hz
  rw [←mul_assoc] at hx
  have he' : b=0 := Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left
    ((hz.trans hx).trans_eq (Nat.add_zero _).symm))
  rw [he',mul_zero] at hx
  omega

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem Stationary.highPeers (ht : P.Stationary μ) (q N : ℕ) :
    Rank.Stationary μ (P.highPeers q N) := by
  constructor
  · intro i
    simp only [Flow.highPeers,Set.ofPred_and,Set.ofPred_exists]
    refine (ht.measurable_sparse i).inter (.iUnion fun m =>
      (MeasurableSet.const _).inter ?_)
    exact measurableSet_le measurable_const
      (measurable_const.mul ((ht.measurable_peers 0 m).comp (ht.space i).measurable))
  intro k
  refine ⟨_,ht.space k,Eventually.of_forall fun ω i => ?_⟩
  simp only [Flow.highPeers,Set.mem_ofPred_eq,P.sparse_spatial,←P.space.add,add_comm k i]

variable [IsFiniteMeasure μ]

theorem Stationary.small_peers (ht : P.Stationary μ) : ∀ᵐ ω ∂μ, P.SmallPeers ω := by
  unfold SmallPeers
  apply ae_all_iff.mpr
  intro q
  have hm : Antitone fun N => P.highPeers q N 0 := by
    rintro m n h ω ⟨he,r,hr,hh⟩
    exact ⟨he,r,h.trans hr,hh⟩
  have he : ∀ᵐ ω ∂μ, ∀ᶠ N in atTop, ω ∉ P.highPeers q N 0 := by
    filter_upwards with ω
    by_cases h : P.Sparse ω 0
    · obtain ⟨N,hN⟩ := eventually_atTop.mp (h (2*(q+1)))
      filter_upwards [eventually_ge_atTop N] with m hm hw
      obtain ⟨_,r,hr,hh⟩ := hw
      rw [P.space.zero] at hh
      exact (hN r (hm.trans hr)).not_ge hh
    exact Eventually.of_forall fun _ hw => h hw.1
  filter_upwards [Rank.thin_ae (ht.highPeers q) hm he] with ω hw
  obtain ⟨N,hN⟩ := hw (q+1)
  filter_upwards [hN,eventually_ge_atTop N] with n hn hN' i hi
  by_contra! hh
  have hb := (Nat.mul_le_mul_left (q+1) (card_le_card (peaks hi hN' hh))).trans_lt hn
  rw [mul_comm] at hb
  exact hh.not_ge ((Nat.le_div_iff_mul_le (Nat.succ_pos q)).mpr hb.le)

theorem Stationary.spread (ht : P.Stationary μ) : ∀ᵐ ω ∂μ, P.Spread ω := by
  have h : Rank.Stationary μ (fun i => {ω | P.Sparse ω i}) := by
    refine ⟨ht.measurable_sparse,fun k => ⟨_,ht.space k,Eventually.of_forall fun ω i => ?_⟩⟩
    simp only [Set.mem_ofPred_eq,P.sparse_spatial,add_comm k i]
  filter_upwards [ht.small_peers,frequent h] with ω hp hf
  exact hp.spread hf

end Flow

end Directions.BandGap.Lift.Rank.Wild
