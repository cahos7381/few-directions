/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.BandLaw

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30.Row
variable {L : ℝ}

open Directions.LatticeGap

theorem uniform_neighborhoods {v : ℤ → ℝ} (h : Diffuse v) (q : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r : ℕ in atTop, ∀ y : ℝ, |y| ≤ 1 →
      q*((ranks r).filter fun i => |v i-y| ≤ δ).card ≤ (ranks r).card := by
  choose ε he hf using fun x => h x q
  obtain ⟨s,_,hs⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).elim_nhds_subcover
    (fun x => Metric.ball x (ε x/2)) (fun x _ => Metric.ball_mem_nhds _ (half_pos (he x)))
  have hs' : s.Nonempty := by
    obtain ⟨x,hx,_⟩ := Set.mem_iUnion₂.mp (hs (show (0:ℝ) ∈ Set.Icc (-1:ℝ) 1 by norm_num))
    exact ⟨x,hx⟩
  obtain ⟨x,hx,hmin⟩ := s.exists_min_image ε hs'
  refine ⟨ε x/2,half_pos (he x),?_⟩
  filter_upwards [(eventually_all_finset s).mpr fun y _ => hf y] with r hr y hy
  obtain ⟨z,hz,hyz⟩ := Set.mem_iUnion₂.mp (hs (abs_le.mp hy))
  apply le_trans _ (hr z hz)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  rw [Metric.mem_ball,Real.dist_eq] at hyz
  exact mem_filter.mpr ⟨hi,by linarith only [hi',hyz,hmin z hz,abs_sub_le (v i) y z]⟩

def close (v : ℤ → ℝ) (r : ℕ) (δ : ℝ) :=
  ((ranks r) ×ˢ (ranks r)).filter (fun p => |v p.1-v p.2| ≤ δ)

theorem close_small {v : ℤ → ℝ} (h : Diffuse v) (hb : ∀ i, |v i| ≤ 1)
    (q : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r : ℕ in atTop, q*(close v r δ).card ≤ (ranks r).card^2 := by
  obtain ⟨δ,hd,he⟩ := uniform_neighborhoods h q
  refine ⟨δ,hd,?_⟩
  filter_upwards [he] with r hr
  unfold close
  rw [card_filter,sum_product,mul_sum]
  apply le_trans _ (show (∑ _i ∈ ranks r, (ranks r).card) ≤ (ranks r).card^2 by
    simp [sq])
  apply sum_le_sum
  intro i _
  have ht := hr (v i) (hb i)
  rw [card_filter] at ht
  simpa only [abs_sub_comm (v i)] using ht

variable {ξ : ProbabilityMeasure Speed}

theorem BandLaw.few_close (h : BandLaw x L ξ) (A : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ((close (short x L) (A*n) δ).card:ℝ) ≤ ε*(n:ℝ)^2 := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((2*(A:ℝ)+1)^2/ε)
  have hq' : 0 < (q:ℝ) := lt_trans (by positivity) hq
  rw [div_lt_iff₀ he] at hq
  obtain ⟨δ,hd,hf⟩ := close_small h.diffuse (fun i => bandVal_bound ..) q
  refine ⟨δ,hd,?_⟩
  by_cases hA : A=0
  · subst A
    have ht : Tendsto (fun n : ℕ => ε*(n:ℝ)^2) atTop atTop :=
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop he
    simp only [zero_mul]
    exact ht.eventually (eventually_ge_atTop _)
  have hmul : StrictMono fun n : ℕ => A*n := fun _ _ hlt => Nat.mul_lt_mul_of_pos_left hlt (Nat.pos_of_ne_zero hA)
  filter_upwards [hmul.tendsto_atTop.eventually hf,
    eventually_ge_atTop 1] with n hn hn'
  rw [ranks_card] at hn
  have hu : (q:ℝ)*(close (short x L) (A*n) δ).card ≤ (2*((A:ℝ)*n)+1)^2 := by
    exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hq'
  apply hu.trans
  apply le_trans (b:=((2*(A:ℝ)+1)*n)^2)
  · apply pow_le_pow_left₀ (by positivity) _ 2
    linarith only [show (1:ℝ) ≤ n by exact_mod_cast hn']
  rw [mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right hq.le (sq_nonneg _)

theorem close_of_along {a b : people x L} {δ : ℝ}
    (hab : |along x L a-along x L b| ≤ δ) :
    |short x L a-short x L b| ≤ δ := by
  rw [short,short,marker_eq,marker_eq,←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hab,abs_nonneg (along x L a-along x L b)]

end Drawing
end Directions.BandGap.Lift.Rank.Wild
