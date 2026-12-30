module

public import Lift30.Local.LocalTight
public import Lift30.Fields.LatticeLaw

/-! # Equivalent forms of tightness in centered integer windows -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift
open Directions.LatticeGap

def AxisTail (f : ℤ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    axisMean 1 n (fun i => if f i ≤ C then 0 else 1) < ε

variable {f : ℤ → ℝ}

theorem MeanTight.axisTail (h : MeanTight atTop id 1 f) : AxisTail (fun i => |f i|) := by
  intro ε hε
  obtain ⟨D,hD,hd⟩ := h ε hε
  refine ⟨D,?_⟩
  filter_upwards [hd] with n hn
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right
    (sum_le_sum ?_) (Nat.cast_nonneg n)) hn
  intro i _
  split
  · exact clipped_nonneg _ hD.le _
  next h' =>
    exact le_min le_rfl ((one_le_div hD).mpr (le_of_not_ge h'))

theorem tail_mass_eq (f : ℤ → ℝ) (C : ℝ) (n : ℕ) :
    axisMean 1 n (fun i => if f i ≤ C then 0 else 1) =
      (((ranks n).filter fun i => C < f i).card:ℝ)/n := by
  rw [axisMean,show intWindow 1 n = ranks n by simp only [intWindow,ranks,one_mul],
    ← sum_boole]
  congr 1
  exact sum_congr rfl fun i _ => by rcases le_or_gt (f i) C with h|h <;>
    simp [h,not_lt_of_ge,not_le_of_gt]

theorem AxisTail.tight (h : AxisTail f) : Tight ranks f := by
  intro q
  obtain ⟨C,hC⟩ := h (1/((q:ℝ)+1)) (by positivity)
  refine ⟨C,?_⟩
  filter_upwards [hC,eventually_gt_atTop 0] with n hn hn'
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  rw [tail_mass_eq,div_lt_div_iff₀ hp (by positivity),one_mul,mul_comm] at hn
  have he : (q+1)*((ranks n).filter fun i => C < f i).card < n := by exact_mod_cast hn
  exact (Nat.mul_le_mul_right _ (Nat.le_succ q)).trans
    (he.le.trans (by rw [ranks_card];omega))

theorem AxisTail.of_tight (h : Tight ranks f) : AxisTail f := by
  intro ε hε
  obtain ⟨q,hq⟩ := exists_nat_gt (3/ε)
  have hq' : 3 < (q:ℝ)*ε := (div_lt_iff₀ hε).mp hq
  obtain ⟨C,hC⟩ := h q
  refine ⟨C,?_⟩
  filter_upwards [hC,eventually_gt_atTop 0] with n hn hn'
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  rw [tail_mass_eq,div_lt_iff₀ hn₀]
  have hc : (q:ℝ)*((ranks n).filter fun i => C < f i).card ≤ 2*(n:ℝ)+1 := by
    rw [ranks_card] at hn
    exact_mod_cast hn
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg q)
  linarith only [hc,hp,mul_lt_mul_of_pos_right hq' hn₀]

theorem axisTail_iff_tight : AxisTail f ↔ Tight ranks f :=
  ⟨AxisTail.tight,AxisTail.of_tight⟩

theorem axisTail_iff_countable : AxisTail f ↔
    ∀ q : ℕ, ∃ k M : ℕ, ∀ n : ℕ, M ≤ n →
      q*((ranks n).filter fun i => (k:ℝ) < f i).card ≤ (ranks n).card := by
  rw [axisTail_iff_tight]
  constructor
  · intro h q
    obtain ⟨C,hC⟩ := h q
    obtain ⟨M,hM⟩ := eventually_atTop.mp hC
    obtain ⟨k,hk⟩ := exists_nat_gt C
    refine ⟨k,M,?_⟩
    intro n hn
    apply le_trans _ (hM _ hn)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro i hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,hk.trans hf⟩
  intro h q
  obtain ⟨k,M,hM⟩ := h q
  exact ⟨k,eventually_atTop.mpr ⟨M,hM⟩⟩

theorem measurableSet_axisTail {Ω : Type*} [MeasurableSpace Ω] {A : Ω → ℤ → ℝ}
    (h : ∀ i, Measurable (fun ω => A ω i)) : MeasurableSet {ω | AxisTail (A ω)} := by
  simp only [axisTail_iff_countable,Set.ofPred_forall,Set.ofPred_exists]
  refine MeasurableSet.iInter fun q => .iUnion fun k => .iUnion fun M =>
    .iInter fun n => .iInter fun _ => ?_
  apply measurableSet_le (measurable_const.mul _) measurable_const
  simp only [card_filter]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_lt measurable_const (h _)) measurable_const measurable_const

end Directions.BandGap.Lift
