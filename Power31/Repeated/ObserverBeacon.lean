/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverPosts

/-!
# The contact bounds at a rooted observation
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Flow

variable {Ω : Type*} (P : Flow Ω)

def Fast (ω : Ω) (a : ℕ) (t i l : ℤ) :=
  ∀ k s, P.speed ω i = P.speed ω k → P.Swap ω s k l →
    (s-t).natAbs ≤ a * (P.rank ω t k - P.rank ω t i).natAbs

def Room (ω : Ω) (a : ℕ) (t i l : ℤ) :=
  ∀ M : ℕ, 0 < M → ∃ v b w c,
    P.speed ω i = P.speed ω v ∧ P.Swap ω b v l ∧ b+M < t ∧
    (P.rank ω t v - P.rank ω t i).natAbs ≤ a*M ∧
    P.speed ω i = P.speed ω w ∧ P.Swap ω c w l ∧ t+M < c ∧
    (P.rank ω t w - P.rank ω t i).natAbs ≤ a*M

structure Beacon (ω : Ω) (a : ℕ) (t i l : ℤ) : Prop where
  crosses : P.Swap ω t i l
  order : P.speed ω i < P.speed ω l
  fast : P.Fast ω a t i l
  room : P.Room ω a t i l

variable {P} {ω : Ω} {a : ℕ} {t r i l : ℤ}

theorem Fast.unroot
    (h : P.Fast (P.root ω t r) a 0 (P.renumber ω t r i) (P.renumber ω t r l)) :
    P.Fast ω a t i l := by
  intro k s he hs
  have hh := h (P.renumber ω t r k) (s-t)
  simp only [renumber,P.speed_root,P.swap_root,P.rank_root,add_zero,add_sub_cancel,
    sub_zero,sub_sub_sub_cancel_right] at hh
  exact hh he (by convert hs using 2)

theorem Room.unroot
    (h : P.Room (P.root ω t r) a 0 (P.renumber ω t r i) (P.renumber ω t r l)) :
    P.Room ω a t i l := by
  intro M hM
  obtain ⟨v,b,w,c,hb⟩ := h M hM
  obtain ⟨v,rfl⟩ := (P.renumber_bij ω t r).2 v
  obtain ⟨w,rfl⟩ := (P.renumber_bij ω t r).2 w
  simp only [renumber,P.speed_root,P.swap_root,P.rank_root,add_zero,
    zero_add,sub_sub_sub_cancel_right] at hb
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hb
  exact ⟨v,t+b,w,t+c,h₁,h₂,by omega,h₄,h₅,h₆,by omega,h₈⟩

theorem Beacon.unroot
    (h : P.Beacon (P.root ω t r) a 0 (P.renumber ω t r i) (P.renumber ω t r l)) :
    P.Beacon ω a t i l := by
  refine ⟨?_,?_,h.fast.unroot,h.room.unroot⟩
  · simpa only [renumber,P.swap_root,add_zero] using h.crosses
  simpa only [renumber,P.speed_root] using h.order

end Directions.BandGap.Lift.Rank.Wild.Flow

namespace Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring Angles Angles.Repeated

variable {B : ℝ} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}
  {z u : ℤ → ℝ} {g : ℕ → ℝ} {i k l j c : ℤ}
  {a m R : ℕ}

theorem partner (hd : RealRead x S w z u g)
    (hxy : (system B).speed x i < (system B).speed x l)
    (he : (system B).speed x i = (system B).speed x k) :
    ∀ᶠ n in atTop, let Q := bead S w n
      Partner (S n).points (Q i) (Q l) (Q k) := by
  have hn : k ≠ l := fun h => hxy.ne (h ▸ he)
  filter_upwards [horizontal_close hd hxy he,hd.data.mem k,hd.data.mem l,hd.data.ne hn]
    with n hh hk hl hn
  exact ⟨mem_offDiag.mpr ⟨hk,hl,hn⟩,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2⟩

theorem marked (hd : RealRead x S w z u g)
    (hb : (system B).Beacon x a j i l) (ha : 0 < a) (hR : 0 < R) (hm : 0 < m)
    (he : (system B).speed x i = (system B).speed x k) (hi : i ≠ k)
    (hr : ((system B).rank x j k - (system B).rank x j i).natAbs ≤ R*m) :
    ∀ᶠ n in atTop, let Q := bead S w n
      Mark (S n).points a R m (Q i,Q l) (Q k) := by
  have hs : (system B).speed x k ≠ (system B).speed x l := he ▸ hb.order.ne
  let d := (system B).contact x k l
  have hkd : (system B).Swap x d k l := hd.model.regular.typical.moves.contacts hs
  have hM : 0 < a*R*m := by positivity
  have hsmall : (d-j).natAbs ≤ a*R*m :=
    (hb.fast _ _ he hkd).trans ((Nat.mul_le_mul_left a hr).trans_eq (mul_assoc ..).symm)
  obtain ⟨v,b,w',c,hv,hb',h₁,h₂,hw,hc,h₃,h₄⟩ := hb.room _ hM
  filter_upwards [hd.data.mem i,hd.data.mem l,hd.data.ne hb.crosses.ne,hd.data.ne hi,
    hd.data.valid j,hd.data.cut_eq hb.crosses,hd.data.cut_eq hkd,hd.data.cut_eq hb',
    hd.data.cut_eq hc,hd.data.col_diff d j,hd.data.col_diff b j,hd.data.col_diff c j,
    read_slot hd.data j v,read_slot hd.data j i,read_slot hd.data j w',
    partner hd hb.order he,partner hd hb.order hv,partner hd hb.order hw]
    with n hmi hml hxy hik hj ht hkd' hb'' hc' hdi hbi hci hvs his hws hk hv' hw'
  change label (S n).points (bead S w n i,bead S w n l) = column (S n).points ((w n).1+j) at ht
  apply mark_of_posts (x:=bead S w n i) (y:=bead S w n l) (S n).regular hj (mem_offDiag.mpr ⟨hmi,hml,hxy⟩) ht hk hv' hw' hik hm hM
  · change cut S w n v l + a*R*m < cut S w n i l
    change cut S w n i l = col S w n j at ht
    omega
  · change cut S w n i l + a*R*m < cut S w n w' l
    change cut S w n i l = col S w n j at ht
    omega
  · change Close (a*R*m) (cut S w n i l) (cut S w n k l)
    change cut S w n i l = col S w n j at ht
    unfold Close
    omega
  · rw [ht]
    change |OneSide.slot (S n).points (col S w n j) (bead S w n v) -
        OneSide.slot (S n).points (col S w n j) (bead S w n i)| ≤ _
    rw [hvs,his,add_sub_add_left_eq_sub,←Int.natCast_natAbs]
    exact_mod_cast h₂
  · rw [ht]
    change |OneSide.slot (S n).points (col S w n j) (bead S w n w') -
        OneSide.slot (S n).points (col S w n j) (bead S w n i)| ≤ _
    rw [hws,his,add_sub_add_left_eq_sub,←Int.natCast_natAbs]
    exact_mod_cast h₄

end Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated
