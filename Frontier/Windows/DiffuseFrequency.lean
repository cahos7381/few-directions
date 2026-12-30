/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.DiffuseHeavy

/-!
# Exact frequencies for each realized recurrent speed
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

def share (v : ℤ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  (#{j ∈ Tail.axis n | v j=a}:ℝ) / (Tail.axis n).card

def front (v : ℤ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  (#{j ∈ range n | v (↑(j:ℕ):ℤ)=a}:ℝ) / n

def back (v : ℤ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  (#{j ∈ range n | v (-(↑(j:ℕ):ℤ))=a}:ℝ) / n

structure Frequency (v : ℤ → ℝ) (a m : ℝ) : Prop where
  right : Tendsto (front v a) atTop (𝓝 m)
  left : Tendsto (back v a) atTop (𝓝 m)
  middle : Tendsto (share v a) atTop (𝓝 m)

def tag (K : ℕ) (a b : ℚ) (ω : Ω) : ℝ :=
  if P.Heavy ω K 0 ∧ (a:ℝ) < P.speed ω 0 ∧ P.speed ω 0 < b then 1 else 0

variable {P} {ω : Ω} {K : ℕ} {i : ℤ} {v : ℤ → ℝ} {a m : ℝ}

theorem Frequency.nonneg (h : Frequency v a m) : 0 ≤ m :=
  ge_of_tendsto' h.middle fun n => by unfold share; positivity

theorem Frequency.of_absent (h : ∀ i, v i ≠ a) : Frequency v a 0 := by
  constructor <;> apply tendsto_const_nhds.congr' <;>
    exact Eventually.of_forall fun n => by simp [front,back,share,h]

theorem Frequency.pos (h : Frequency (P.speed ω) (P.speed ω i) m) (hi : ¬P.Sparse ω i) :
    0 < m := by
  refine lt_of_le_of_ne h.nonneg ?_
  intro hm
  apply hi
  intro q
  rw [←hm] at h
  filter_upwards [h.middle.eventually_lt_const (show (0:ℝ) < 1/((3*q+1:ℕ):ℝ) by positivity),
    eventually_gt_atTop 1] with n hn hn'
  unfold share at hn
  rw [Tail.size_axis,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at hn
  have he : (3*q+1)*(P.peers ω i n).card < 2*n+1 := by exact_mod_cast hn
  rw [add_mul,mul_assoc] at he
  omega

theorem frequency_of_tag {F : Ω → ℝ}
    (he : ∀ j : ℤ, F (P.space.move j ω) = if v j=a then 1 else 0)
    (hp : Tendsto (fun n => birkhoffAverage ℝ P.space.pos F n ω) atTop (𝓝 m))
    (hm : Tendsto (fun n => birkhoffAverage ℝ P.space.neg F n ω) atTop (𝓝 m)) :
    Frequency v a m := by
  have h₁ : Tendsto (front v a) atTop (𝓝 m) := by
    apply hp.congr'
    filter_upwards with n
    simp only [birkhoffAverage,birkhoffSum,smul_eq_mul,←P.space.nat_move,he,
      sum_boole,front,div_eq_inv_mul]
  have h₂ : Tendsto (back v a) atTop (𝓝 m) := by
    apply hm.congr'
    filter_upwards with n
    simp only [birkhoffAverage,birkhoffSum,smul_eq_mul,←P.space.neg_move,he,
      sum_boole,back,div_eq_inv_mul]
  refine ⟨h₁,h₂,?_⟩
  let g : ℤ → ℝ := fun j => if v j=a then 1 else 0
  have hu : Tendsto (Rank.ray (fun n => g n)) atTop (𝓝 m) := by
    unfold Rank.ray
    simpa only [g,sum_boole,front,Nat.cast_add,Nat.cast_one,div_eq_inv_mul]
      using (tendsto_add_atTop_iff_nat 1).mpr h₁
  have hv : Tendsto (Rank.ray (fun n => g (-(n:ℤ)))) atTop (𝓝 m) := by
    unfold Rank.ray
    simpa only [g,sum_boole,back,Nat.cast_add,Nat.cast_one,div_eq_inv_mul]
      using (tendsto_add_atTop_iff_nat 1).mpr h₂
  apply (Rank.combine g hu hv).congr'
  filter_upwards with n
  simp only [g,sum_boole,share,div_eq_inv_mul]
  rfl

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem Stationary.frequency (h : P.Stationary μ) :
    ∀ᵐ ω ∂μ, (∀ i, ¬P.Sparse ω i) → ∀ a : ℝ, ∃ m, Frequency (P.speed ω) a m := by
  have ht (K : ℕ) (l r : ℚ) :
      ∀ᵐ ω ∂μ, ∃ m, Tendsto (fun n => birkhoffAverage ℝ P.space.pos
        (P.tag K l r) n ω) atTop (𝓝 m) ∧ Tendsto (fun n => birkhoffAverage ℝ P.space.neg
          (P.tag K l r) n ω) atTop (𝓝 m) := by
    have hm : Measurable (P.tag K l r) := Measurable.ite
      ((h.measurable_heavy K 0).inter
        ((measurableSet_lt measurable_const (h.measurable_speed 0)).inter
          (measurableSet_lt (h.measurable_speed 0) measurable_const)))
        measurable_const measurable_const
    have hb (ω) : |P.tag K l r ω| ≤ 1 := by unfold tag; split <;> simp
    have hp : MeasurePreserving P.space.pos μ μ := h.space 1
    have hn : MeasurePreserving P.space.neg μ μ := h.space (-1)
    filter_upwards [pointwise hp hm hb,Average.reverse hp hn P.space.inverse
      P.space.inverse' hm hb] with ω h₁ h₂
    exact ⟨_,h₁,h₂⟩
  filter_upwards [h.finite_heavy,ae_all_iff.mpr fun K => ae_all_iff.mpr fun l =>
    ae_all_iff.mpr (ht K l)] with ω hf hw hs a
  by_cases ha : ∃ i, P.speed ω i = a
  · obtain ⟨i,rfl⟩ := ha
    obtain ⟨K,hK⟩ := heavy_of_nonsparse (hs i)
    obtain ⟨l,r,hl⟩ := hK.isolate (hf K)
    obtain ⟨m,hp,hn⟩ := hw K l r
    refine ⟨m,frequency_of_tag ?_ hp hn⟩
    intro j
    simp only [tag,P.heavy_spatial,P.speed_spatial,zero_add,hl]
  exact ⟨0,Frequency.of_absent (not_exists.mp ha)⟩

end Flow

end Directions.BandGap.Lift.Rank.Wild
