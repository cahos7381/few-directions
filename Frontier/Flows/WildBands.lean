/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildUnbounded

/-!
# Repeated separated bands in the order of limiting abscissae
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {v x u τ : ℤ → ℝ} {p q r : ℤ}

def TwoBands (v x : ℤ → ℝ) : Prop :=
  ∃ a b ε δ, 0 < ε ∧ 0 < δ ∧ ∀ i k, |v i-v a| ≤ ε → |v k-v b| ≤ ε → δ ≤ x i-x k

theorem OppositeOrder.bands (hx : OppositeOrder v x)
    (he : ∀ i k, v i = v k → x i = x k)
    (hp : v p < v q) (hr : v q < v r) : TwoBands v x := by
  by_cases hh : ∃ a b c f, v a < v b ∧ v b < v c ∧ v c < v f
  · obtain ⟨a,b,c,f,h₁,h₂,h₃⟩ := hh
    obtain ⟨ε,hε,hε'⟩ := exists_between (lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₃))
    obtain ⟨ha,hb⟩ := lt_min_iff.mp hε'
    refine ⟨a,f,ε,x b-x c,hε,sub_pos.mpr (hx h₂),?_⟩
    intro i k hi hk
    have hi' : v i < v b := by linarith [abs_le.mp hi]
    have hk' : v c < v k := by linarith [abs_le.mp hk]
    exact sub_le_sub (hx hi').le (hx hk').le
  obtain ⟨ε,hε,ha,hb⟩ := middle_radius hp hr
  refine ⟨p,r,ε,x p-x r,hε,sub_pos.mpr (hx (hp.trans hr)),?_⟩
  intro i k hi hk
  have h₁ : v i < v q := by linarith [abs_le.mp hi]
  have h₂ : v q < v k := by linarith [abs_le.mp hk]
  have hi' : v i ≤ v p := le_of_not_gt fun h => hh ⟨p,i,q,r,h,h₁,hr⟩
  have hk' : v r ≤ v k := le_of_not_gt fun h => hh ⟨p,q,k,r,hp,h₂,h⟩
  have weak {a b : ℤ} (h : v a ≤ v b) : x b ≤ x a := by
    rcases h.eq_or_lt with h|h
    · exact (he _ _ h).ge
    exact (hx h).le
  exact sub_le_sub (weak hi') (weak hk')

theorem TwoBands.rising (hb : TwoBands v x) (hw : Windows d v v) (hl : Levels d x u τ)
    (hu : Monotone u) (ht : Monotone τ) (hj : ∃ j, 0 < τ j) : Tendsto u atTop atTop := by
  obtain ⟨a,b,ε,δ,he,hd,hb⟩ := hb
  obtain ⟨N,hN⟩ := hw.ordered b a he
  obtain ⟨j,hj⟩ := hj
  let t := max j (N:ℤ)
  have hpos : 0 < τ t := hj.trans_le (ht (le_max_left ..))
  apply spreads hu (mul_pos hpos hd)
  intro m
  obtain ⟨i,k,hi,_,hr,hi',hk'⟩ := hN t (by unfold t; omega) m
  exact ⟨i,k,hi,by linarith only [hl hr,mul_le_mul_of_nonneg_left (hb k i hk' hi') hpos.le]⟩

end Directions.BandGap.Lift.Rank.Wild
