/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.PaintCompare

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30
open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {Z S : ℝ}

namespace Kit
variable {D : Kit x L} {n : ℕ}

variable {W : Set (labels x L)} {Y : Set (people x L)} {C : Fin 6 → Finset (people x L)}
  {i₀ i₁ i₂ : Fin 6} {f : Fin 6 → people x L}

variable {A U : people x L → ℝ} {c : labels x L → ℝ} {H R : ℝ}

variable {δ ε : ℝ}

attribute [local irreducible] velocity
namespace Packet
variable {F : Packet D} {π : ProbabilityMeasure MacroPoint}

open Walking
variable {j k i t a₀ : ℤ} {y : Scene B} {ν : ProbabilityMeasure (Scene B)}

def columnTotal (F : Packet D) (n : ℕ) (j : ℤ) :=
  ∑ k ∈ F.span n, entry (F.paint n (j,k))

theorem columnTotal_eq (hx : Nice L x) (h : F.Screen n) (hj : j ∈ F.span n) :
    F.columnTotal n j = ∑ i ∈ F.horizon n, F.term n j i := by
  symm
  apply sum_bij_ne_zero (fun i _ _ => (system B).rank x j i)
  · exact fun _ _ hi => (term_bounds hx h hj hi).2
  · exact fun _ _ _ _ _ _ he => ((system B).bij x j).1 he
  · intro k _ hk
    obtain ⟨i,rfl⟩ := ((system B).bij x j).2 k
    rw [←term_rank hx h hj] at hk
    exact ⟨i,(term_bounds hx h hj hk).1,hk,rfl⟩
  exact fun i _ _ => term_rank hx h hj i

theorem columnTotal_active (hx : Nice L x) (h : F.Screen n) (ha : a.val ∈ F.span n) :
    F.columnTotal n a = (F.horizon n).card * |F.output n a| := by
  have he : |F.output n a| = F.direction n a * F.output n a := by
    rw [direction]
    split
    · rename_i h
      rw [abs_of_nonneg h,one_mul]
    rename_i h
    rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  rw [columnTotal_eq hx h ha,he]
  unfold term
  have hb : F.factor n a = Second.weight (F.speedMark n a) := by
    rw [factor,ite_eq_left a.property]
  rw [←mul_sum,output,Score.weighted,Score.net,law,integral_sample,hb]
  have hn : ((F.horizon n).card:ℝ) ≠ 0 := by
    exact_mod_cast (F.horizon_nonempty n).card_pos.ne'
  field_simp

theorem columnTotal_nonneg (hx : Nice L x) (h : F.Screen n) (hj : j ∈ F.span n) :
    0 ≤ F.columnTotal n j := by
  by_cases ha : j ∈ labels x L
  · rw [columnTotal_active (a:=⟨j,ha⟩) hx h hj]
    positivity
  exact le_of_eq (sum_eq_zero (fun _ _ => entry_inactive F n ha _)).symm

theorem output_eq (F : Packet D) (n : ℕ) (a : labels x L) :
    F.output n a = Score.weighted L (Walking.center L x)
      (F.law n) (F.momentAt n a) (F.c n a) := by
  rw [output,speed_in]
  rfl

theorem total_small (hx : Nice L x) (h : F.Screen n) (hε : 0 < ε)
    (q : ℕ) (hu : Walking.total (F.N n) (F.paint n)/(F.size n)^2 < ε/(q+1:ℝ)) :
    ∃ J : Finset ℤ, q*J.card ≤ F.N n ∧ ∀ a, |F.momentAt n a| < 2 →
      ε < |Score.weighted L (Walking.center L x) (F.law n) (F.momentAt n a) (F.c n a)| →
      a.val ∈ J := by
  let J := (F.span n).filter (fun j => j ∈ labels x L ∧ ε < |F.output n j|)
  have hsub : J ⊆ F.span n := filter_subset _ _
  refine ⟨J,?_,fun a ha he => mem_filter.mpr
    ⟨h.covers _ ha,a.property,by rwa [output_eq]⟩⟩
  have h₁ : (J.card:ℝ)*(F.size n * ε) ≤ Walking.total (F.N n) (F.paint n) := by
    rw [←nsmul_eq_mul,←sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=F.columnTotal n) hsub
      (fun _ hj _ => columnTotal_nonneg hx h hj))
    apply sum_le_sum
    intro j hj
    obtain ⟨hj,ha,he⟩ := mem_filter.mp hj
    rw [columnTotal_active (a:=⟨j,ha⟩) hx h hj]
    exact mul_le_mul (F.horizon_scale n).1 he.le hε.le (by positivity)
  have hn := F.size_pos n
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hu
  have h₂ : (q:ℝ)*J.card < F.size n := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hn hε).le
    linarith only [hu,mul_le_mul_of_nonneg_right h₁ (show (0:ℝ) ≤ q+1 by positivity),
      show (0:ℝ) ≤ J.card*(F.size n*ε) by positivity]
  exact_mod_cast h₂.le

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
