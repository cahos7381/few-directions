/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildJoined

/-!
# Reversing the physical sweep and reflecting its abscissae
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {v : ℤ → ℝ} {s : Scale} {t X U : Clock} {h : ℤ} {n : ℕ}

def mirror (t : Clock) : Clock := fun n j => -t n (-j-1)

def reflectScale (s : Scale) : Scale where
  le e h := s.le (-e-2) (-h-2)
  trans he hh := s.trans he hh
  total _ _ := s.total _ _

theorem mirror_edge (t : Clock) (h : ℤ) (n : ℕ) :
    mirror t n (h+1) - mirror t n h = t n (-h-2+1) - t n (-h-2) := by
  rw [mirror,mirror,neg_sub_neg,show -(h+1)-1 = -h-2 by omega,show -h-2+1 = -h-1 by omega]

theorem mirror_lag (t : Clock) (h e : ℤ) :
    lag (mirror t) h e (e+1) = lag t (-h-2) (-e-2) (-e-2+1) := by
  funext n
  rw [lag,lag,mirror_edge,mirror_edge]

theorem mirror_reads (hr : Reads s t) : Reads (reflectScale s) (mirror t) := by
  constructor
  · intro i j hij
    exact (hr.strict (show -j-1 < -i-1 by omega)).mono fun _ h => neg_lt_neg h
  · intro e k hk
    unfold FiniteLag
    rw [mirror_lag]
    exact hr.finite hk
  intro e k hk
  rw [mirror_lag]
  exact hr.escape hk

theorem AccurateHits.reverse (hd : AccurateHits d v) : AccurateHits d.rev (-v) := by
  refine ⟨fun j => hd.distinct (-j),?_,?_⟩
  · intro i
    have hn : Injective (Neg.neg : ℤ → ℤ) := neg_involutive.injective
    apply ((hd.drifts i).comp hn.tendsto_cofinite).neg.congr'
    filter_upwards with j
    simp only [Function.comp_apply,Matrix.rev,Int.cast_neg,div_neg,neg_neg]
  intro l r i k hlr hiv
  have he := hd.order (neg_le_neg hlr) (show v i ≠ v k from mt (congrArg Neg.neg) hiv)
  simp only [Matrix.rev,Flip] at he ⊢
  omega

theorem Realizes.reverse (he : Realizes d v t X U) :
    Realizes d.rev (-v) (mirror t) (-X) U := by
  intro x y hxy
  filter_upwards [he x y (mt (congrArg Neg.neg) hxy)] with n hn
  simp only [Matrix.rev,Pi.neg_apply,mirror,show -(-d.hit x y-1)-1=d.hit x y by omega,hn]
  ring

theorem RankedX.reverse (hx : RankedX v X) : RankedX (-v) (-X) := by
  intro i k hi
  exact (hx (neg_lt_neg_iff.mp hi)).mono fun _ h => neg_lt_neg h

theorem Covers.reverse (hc : Covers s h n) : Covers (reflectScale s) (-h-2) n := by
  intro k hl hr
  change s.le (-k-2) (-(-h-2)-2)
  rw [show -(-h-2)-2=h by omega]
  exact hc _ (by omega) (by omega)

theorem Joined.right (hj : Joined d.rev (-v) n) (hd : AccurateHits d v)
    (hs : Covers s h n) (hr : Reads s t) (he : Realizes d v t X U) (hx : RankedX v X) :
    s.le ((n:ℤ)-1) h := by
  have hm := hj.controls hd.reverse hs.reverse (mirror_reads hr) he.reverse hx.reverse
  change s.le (-(-(n:ℤ)-1)-2) (-(-h-2)-2) at hm
  simpa only [show -(-(n:ℤ)-1)-2=(n:ℤ)-1 by omega,show -(-h-2)-2=h by omega] using hm

end Directions.BandGap.Lift.Rank.Wild
