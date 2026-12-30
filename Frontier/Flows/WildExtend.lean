/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildWing

/-!
# Triangles propagate control of clock gaps beyond both endpoints
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

variable {d : Matrix} {v : ℤ → ℝ} {n : ℕ} {x y l : ℤ} {s : Scale} {h : ℤ}

theorem AccurateHits.eventually_lt (hd : AccurateHits d v) (hv : v x < v y) :
    ∀ᶠ j in atTop, d.rank j x < d.rank j y := by
  have hh := Tendsto.eventually_lt (hd.drifts x) (hd.drifts y) hv
  filter_upwards [hh.filter_mono atTop_le_cofinite,eventually_gt_atTop (0:ℤ)] with j hj hn
  have hn' : (0:ℝ) < j := by exact_mod_cast hn
  exact_mod_cast (div_lt_div_iff_of_pos_right hn').mp hj

theorem AccurateHits.past (hd : AccurateHits d v) (hp : d.rank l x < d.rank l y)
    (hv : v x < v y) : d.hit x y < l := by
  obtain ⟨j,hj,hj'⟩ := ((hd.eventually_lt hv).and (eventually_gt_atTop (d.hit x y))).exists
  by_contra! hn
  have he := (hd.order (hn.trans hj'.le) hv.ne).mpr ⟨hn,hj'⟩
  unfold Flip at he
  omega

theorem AccurateHits.future (hd : AccurateHits d v) (hp : d.rank l x < d.rank l y)
    (hv : v y < v x) : l ≤ d.hit x y := by
  obtain ⟨j,hj,hj'⟩ := ((hd.eventually_lt hv).and (eventually_ge_atTop l)).exists
  exact ((hd.order hj' hv.ne').mp (Or.inl ⟨hp,hj⟩)).1

def Covers (s : Scale) (h : ℤ) (n : ℕ) : Prop := s.Pass h (-(n:ℤ)) ((n:ℤ)-1)

theorem TransitiveHits.inner (ht : TransitiveHits d v s) (hd : AccurateHits d v)
    (hc : Covers s h n) {x y z : ℤ} (hx : v x ≠ v z) (hy : v z ≠ v y)
    (he : v x ≠ v y) (h₁ : Flip (d.rank (-(n:ℤ))) (d.rank n) x z)
    (h₂ : Flip (d.rank (-(n:ℤ))) (d.rank n) z y) :
    -(n:ℤ) ≤ d.hit x z ∧ d.hit x z < (n:ℤ) ∧ s.Linked h (d.hit x z) (d.hit x y) := by
  obtain ⟨ha,hb⟩ := (hd.order (by omega) hx).mp h₁
  obtain ⟨ha',hb'⟩ := (hd.order (by omega) hy).mp h₂
  exact ⟨ha,hb,ht hx hy he h ⟨fun k hl hr => hc _ (by omega) (by omega),
    fun k hl hr => hc _ (by omega) (by omega)⟩⟩

theorem TransitiveHits.extend_left (ht : TransitiveHits d v s) (hd : AccurateHits d v)
    (hc : Covers s h n) (hw : Wing d v n) : s.le (-(n:ℤ)-1) h := by
  obtain ⟨x,y,z,hx,hy,hp,h₁,h₂⟩ := hw
  obtain ⟨ha,_,hlink⟩ := ht.inner hd hc hx.ne' (hx.trans hy).ne hy.ne h₁ h₂
  have hb := hd.past hp hy
  exact hlink.2 _ (by omega) (by omega)

theorem TransitiveHits.extend_right (ht : TransitiveHits d v s) (hd : AccurateHits d v)
    (hc : Covers s h n) (hw : Wing d.rev (-v) n) : s.le ((n:ℤ)-1) h := by
  obtain ⟨x,y,z,hx,hy,hp,h₁,h₂⟩ := hw
  simp only [Matrix.rev,neg_neg,Pi.neg_apply,neg_lt_neg_iff] at hx hy hp h₁ h₂
  obtain ⟨_,hb,hlink⟩ := ht.inner hd hc hx.ne (hy.trans hx).ne' hy.ne' h₁.reverse h₂.reverse
  have ha := hd.future hp hy
  exact hlink.1 _ (by omega) (by omega)

end Directions.BandGap.Lift.Rank.Wild
