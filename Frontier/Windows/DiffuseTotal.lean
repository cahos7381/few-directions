/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.DiffuseFrequency
public import Frontier.Windows.DiffuseUniform

/-!
# Normalization and arbitrarily accurate finite covers by speeds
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

def remainder (K : ℕ) (i : ℤ) : Set Ω := {ω | ¬P.Sparse ω i ∧ ¬P.Heavy ω K i}

def FiniteSpeeds (ω : Ω) : Prop :=
  ∀ q : ℕ, ∃ A : Finset ℝ, ∀ᶠ n in atTop, q*#{i ∈ Tail.axis n | P.speed ω i ∉ A} < n

def Atomic (ω : Ω) : Prop :=
  ∃ f : ℝ → ℝ, HasSum f 1 ∧ (∀ a, 0 ≤ f a) ∧
    (∀ i, 0 < f (P.speed ω i)) ∧ ∀ a, Frequency (P.speed ω) a (f a)

variable {P} {ω : Ω} {v f : ℝ → ℝ}

theorem share_finite (v : ℤ → ℝ) (A : Finset ℝ) (n : ℕ) :
    ∑ a ∈ A, share v a n =
      (#{i ∈ Tail.axis n | v i ∈ A}:ℝ) / (Tail.axis n).card := by
  simp only [share,←sum_div]
  simp_rw [←sum_boole (R:=ℝ)]
  rw [sum_comm]
  apply congrArg (· / ((Tail.axis n).card:ℝ))
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq]

theorem FiniteSpeeds.normalized (h : P.FiniteSpeeds ω)
    (hf : ∀ a, Frequency (P.speed ω) a (f a)) : HasSum f 1 := by
  have hu (A : Finset ℝ) : Tendsto (fun n => ∑ a ∈ A, share (P.speed ω) a n)
      atTop (𝓝 (∑ a ∈ A, f a)) := tendsto_finsetSum _ fun a _ => (hf a).middle
  have hn : 0 ≤ f := fun a => (hf a).nonneg
  have hb (A : Finset ℝ) : ∑ a ∈ A, f a ≤ 1 := by
    apply le_of_tendsto' (hu A)
    intro n
    rw [share_finite,div_le_one (by rw [Tail.size_axis];positivity)]
    exact_mod_cast card_filter_le ..
  have hs := summable_of_sum_le hn hb
  suffices ∑' a, f a = 1 by rw [←this]; exact hs.hasSum
  refine le_antisymm (hs.tsum_le_of_sum_le hb) ?_
  by_contra! hh
  obtain ⟨q,hq⟩ := exists_nat_one_div_lt (sub_pos.mpr hh)
  obtain ⟨A,hA⟩ := h (q+1)
  have he : 1 ≤ (∑ a ∈ A, f a) + 1/((q:ℝ)+1) := by
    apply ge_of_tendsto ((hu A).add_const _)
    filter_upwards [hA] with n h'
    let b := #{i ∈ Tail.axis n | P.speed ω i ∉ A}
    have hd : 0 < ((Tail.axis n).card:ℝ) := by rw [Tail.size_axis]; positivity
    have hr : (b:ℝ)/(Tail.axis n).card ≤ 1/((q:ℝ)+1) := by
      rw [div_le_div_iff₀ hd (by positivity),one_mul,mul_comm,Tail.size_axis]
      exact_mod_cast (show (q+1)*b ≤ 2*n+1 from h'.le.trans (by omega))
    rw [share_finite]
    apply (le_of_eq _).trans (add_le_add_right hr _)
    rw [←add_div,←Nat.cast_add,card_filter_add_card_filter_not,div_self hd.ne']
  have ht := hs.sum_le_tsum A fun i _ => hn i
  linarith

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem Stationary.thin_remainder (h : P.Stationary μ) : ∀ᵐ ω ∂μ, Thin P.remainder ω := by
  apply Rank.thin_ae
  · intro K
    refine ⟨fun i => ((h.measurable_sparse i).compl.inter (h.measurable_heavy K i).compl),
      fun t => ⟨_,h.space t,Eventually.of_forall fun ω i => ?_⟩⟩
    simp only [remainder,Set.mem_ofPred_eq,P.sparse_spatial,P.heavy_spatial,add_comm t i]
  · exact fun _ _ h ω hw => ⟨hw.1,fun hh => hw.2 (hh.mono h)⟩
  filter_upwards with ω
  by_cases hs : P.Sparse ω 0
  · exact Eventually.of_forall fun _ he => he.1 hs
  obtain ⟨K,hK⟩ := heavy_of_nonsparse hs
  filter_upwards [eventually_ge_atTop K] with k hk he
  exact he.2 (hK.mono hk)

theorem Stationary.finite_speeds (h : P.Stationary μ) :
    ∀ᵐ ω ∂μ, (∀ i, ¬P.Sparse ω i) → P.FiniteSpeeds ω := by
  filter_upwards [h.finite_heavy,h.thin_remainder] with ω hf ht hs q
  obtain ⟨K,hK⟩ := ht q
  refine ⟨(hf K).toFinset,?_⟩
  filter_upwards [hK] with n hn
  apply lt_of_le_of_lt _ hn
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,hs i,fun he => hi' ((hf K).mem_toFinset.mpr ⟨i,he,rfl⟩)⟩

theorem Stationary.atomic (h : P.Stationary μ) :
    ∀ᵐ ω ∂μ, (∀ i, ¬P.Sparse ω i) → P.Atomic ω := by
  filter_upwards [h.finite_speeds,h.frequency] with ω ht hm hs
  choose f hf using hm hs
  exact ⟨f,(ht hs).normalized hf,fun a => (hf a).nonneg,
    fun i => (hf _).pos (hs i),hf⟩

end Flow

end Directions.BandGap.Lift.Rank.Wild
