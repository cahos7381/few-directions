/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildLocal
public import Frontier.Flows.WildPattern

/-!
# Speed classes of zero upper density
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

def peers (ω : Ω) (i : ℤ) (n : ℕ) : Finset ℤ :=
  (Tail.axis n).filter fun j => P.speed ω j = P.speed ω i

def Sparse (ω : Ω) (i : ℤ) : Prop :=
  ∀ q : ℕ, ∀ᶠ n in atTop, q*(P.peers ω i n).card < n

theorem sparse_eq {ω : Ω} {i j : ℤ} (h : P.speed ω i = P.speed ω j) :
    P.Sparse ω i ↔ P.Sparse ω j := by simp only [Sparse,peers,h]

variable {P} {ω ω' : Ω} {i j t a : ℤ}

theorem Sparse.pull {f : ℤ → ℤ} (h : P.Sparse ω' (f i)) (hi : Injective f)
    (he : ∀ j, P.speed ω' (f j) = P.speed ω j)
    (hb : ∀ᶠ n in atTop, ∀ j ∈ Tail.axis n, f j ∈ Tail.axis (3*n)) :
    P.Sparse ω i := by
  intro q
  have ht : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  filter_upwards [ht.eventually (h (3*q)),hb] with n hn hB
  have hu : (P.peers ω i n).card ≤ (P.peers ω' (f i) (3*n)).card := by
    refine card_le_card_of_injOn f ?_ hi.injOn
    intro j hj
    obtain ⟨hj,hje⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hB _ hj,by rw [he,he,hje]⟩
  rw [mul_assoc] at hn
  exact (Nat.mul_le_mul_left q hu).trans_lt (lt_of_mul_lt_mul_left hn (by omega))

theorem Sparse.translate (h : P.Sparse ω (i+a)) : P.Sparse (P.space.move a ω) i := by
  refine h.pull (f:=fun j => j+a) (add_left_injective a)
    (fun j => (P.speed_spatial ω a j).symm) ?_
  filter_upwards [eventually_ge_atTop a.natAbs] with n hn j hj
  simp only [Tail.axis,mem_Icc] at hj ⊢
  omega

theorem sparse_spatial (P : Flow Ω) (ω : Ω) (a i : ℤ) :
    P.Sparse (P.space.move a ω) i ↔ P.Sparse ω (i+a) := by
  refine ⟨fun h => ?_,Sparse.translate⟩
  have he : P.Sparse (P.space.move a ω) (i+a + -a) := by simpa
  simpa only [←P.space.add,neg_add_cancel,P.space.zero] using he.translate

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem Stationary.measurable_peers (h : P.Stationary μ) (i : ℤ) (n : ℕ) :
    Measurable fun ω => (P.peers ω i n).card := by
  have he (ω) : (P.peers ω i n).card =
      ∑ j ∈ Tail.axis n, if P.speed ω j = P.speed ω i then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    rfl
  simp_rw [he]
  exact Finset.measurable_sum _ fun j _ => Measurable.ite
    (measurableSet_eq_fun (h.measurable_speed j) (h.measurable_speed i))
    measurable_const measurable_const

theorem Stationary.measurable_sparse (h : P.Stationary μ) (i : ℤ) :
    MeasurableSet {ω | P.Sparse ω i} := by
  simp only [Sparse,eventually_atTop,Set.ofPred_forall,Set.ofPred_exists]
  exact .iInter fun q => .iUnion fun N => .iInter fun n =>
    .iInter fun _ => measurableSet_lt
      (measurable_const.mul (h.measurable_peers i n)) measurable_const

theorem Stationary.integrable_rank (h : P.Stationary μ) (hi : Integrable P.stepSize μ) (t : ℤ) :
    Integrable (fun ω => (P.rank ω t 0 : ℝ)) μ := by
  have hh (k : ℤ) := ((h.follow k).integrable_comp hi.aestronglyMeasurable).mpr hi
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg t
  · simp_rw [← P.forward_sum]
    exact integrable_finsetSum _ fun i _ => by simpa only [P.follow.nat_move,Function.comp_def] using hh i
  suffices Integrable (fun ω => -(P.rank ω (-(n:ℤ)) 0 : ℝ)) μ by
    simpa only [Pi.neg_def,neg_neg] using this.neg
  simp_rw [← P.reverse_sum]
  exact integrable_finsetSum _ fun i _ => by
    simpa only [P.follow.neg_move,Function.comp_def,Function.iterate_succ_apply] using
      hh (-(↑(i+1) : ℤ))

variable [IsFiniteMeasure μ]

theorem Stationary.remote_time (ht : P.Stationary μ) (hi : Integrable P.stepSize μ) (t : ℤ) :
    ∀ᵐ ω ∂μ, ∀ᶠ i : ℤ in cofinite, |P.rank ω t i - i| * 2 ≤ |i| := by
  let f (ω) := (P.rank ω t 0 : ℝ)
  have hm : Measurable f := (measurable_of_countable _).comp (ht.ranks t 0)
  have hu := ht.integrable_rank hi t
  filter_upwards [sublinear_term (ht.space 1) hm hu,
    sublinear_term (ht.space (-1)) hm hu] with ω h₁ h₂
  have hw : Tendsto (fun i : ℤ => f (P.space.move i ω)/(i:ℝ)) cofinite (𝓝 0) := by
    apply Rank.Flow.integer_limit
    · simpa only [P.space.nat_move, Axis.pos, Int.cast_natCast] using h₁
    simpa only [P.space.neg_move,Axis.neg,Int.cast_neg,Int.cast_natCast,div_neg,neg_zero] using h₂.neg
  have hh := hw.abs.eventually (eventually_lt_nhds (show |(0:ℝ)| < 1/2 by norm_num))
  filter_upwards [hh,show ∀ᶠ i : ℤ in cofinite, i ≠ 0 from
    eventually_cofinite.mpr (by simp)] with i he hn
  have hp : 0 < |(i:ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  dsimp only [f] at he
  rw [P.spatial,zero_add,abs_div,div_lt_iff₀ hp] at he
  exact_mod_cast (show |((P.rank ω t i-i:ℤ):ℝ)| * 2 ≤ |(i:ℝ)| by linarith)

omit [MeasurableSpace Ω] in
theorem Sparse.back (h : P.Sparse (P.root ω t a) (P.renumber ω t a i))
    (hr : ∀ᶠ j : ℤ in cofinite, |P.rank ω t j - j| * 2 ≤ |j|) : P.Sparse ω i := by
  refine h.pull (P.renumber_bij ω t a).1 (P.speed_root ω t a) ?_
  obtain ⟨M,hM⟩ := ((eventually_cofinite.mp hr).image
    (fun j => (P.rank ω t j).natAbs)).bddAbove
  filter_upwards [eventually_ge_atTop a.natAbs,eventually_ge_atTop M] with n hn hN j hj
  simp only [Tail.axis,mem_Icc,renumber] at hj ⊢
  by_cases hh : |P.rank ω t j - j| * 2 ≤ |j|
  · simp only [abs_eq_max_neg] at hh
    omega
  have hx : (P.rank ω t j).natAbs ≤ M := hM (Set.mem_image_of_mem _ hh)
  omega

theorem Stationary.sparse_roots (ht : P.Stationary μ) (hi : Integrable P.stepSize μ) :
    ∀ᵐ ω ∂μ, ∀ t a i, P.Sparse (P.root ω t a) (P.renumber ω t a i) ↔ P.Sparse ω i := by
  filter_upwards [ae_all_iff.mpr (ht.remote_time hi),ae_all_iff.mpr fun t =>
    ae_all_iff.mpr fun a => (ht.root t a).quasiMeasurePreserving.ae (ht.remote_time hi (-t))]
    with ω h₁ h₂ t a i
  refine ⟨fun h => h.back (h₁ t),fun h => ?_⟩
  apply Sparse.back (h:=?_) (h₂ t a) (a := -a)
  rw [renumber,renumber,P.rank_root,P.root_root,add_neg_cancel,add_neg_cancel,P.initial,
    sub_neg_eq_add,sub_add_cancel,Flow.root,P.time.zero,P.space.zero]
  exact h

end Flow

end Directions.BandGap.Lift.Rank.Wild
