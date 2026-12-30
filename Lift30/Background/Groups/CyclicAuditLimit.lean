module

public import Lift30.Background.Groups.CyclicAuditNormalize
public import Lift30.Background.Groups.CyclicAuditDecisions

/-!
# Order bounds and all five to seven point exclusions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Mask

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M s z offset fuel mask rem : ℕ}
open Pressure

def Table (n m N : ℕ) : Prop :=
  m≤N ∧ m≤n.choose 2 ∧
  (n=5 → m=10 → 11≤N) ∧
  (n=6 → m=14 → 16≤N) ∧
  (n=6 → m=15 → 19≤N) ∧
  (n=7 → m=18 → 19≤N) ∧
  (n=7 → m=19 → 20≤N) ∧
  (n=7 → m=20 → N=24 ∨ 26≤N) ∧
  (n=7 → m=21 → 28≤N)

theorem full_bound (hp : 0<N) (hf : FitsOrder P N) (hn : 0<P.card)
    (hm : (lines P).card=P.card.choose 2) : P.card^2≤N+3*P.card := by
  have h := jamison_all_distinct_order hp hn hf hm
  unfold parityCost at h
  split at h <;> omega

theorem missing_one (hp : 0<N) (hf : FitsOrder P N)
    (hc : P.card=7) (he : (lines P).card=20) : N=24 ∨ 26≤N := by
  have hh := hf.count hp
  have ht := certify hp hf
  rw [hc,he] at ht
  by_contra! ha
  have hd : Pressure.loss P=1 := by rw [Pressure.loss,hc,he];decide
  have hb : parityCost N=1 ∨ parityCost N=2 := by unfold parityCost;split <;> simp
  have h := jamison_order_loss_strict hp (by omega) hf (by omega) (by
    rw [hc,hd]
    rcases hb with hb|hb <;> rw [hb] <;> decide)
  rw [hc,hd] at h
  rw [he] at hh
  have hu : N≤25 := by omega
  interval_cases N
  · norm_num [parityCost,Nat.odd_iff] at h
  · norm_num [parityCost,Nat.odd_iff] at h
  · simp [no_7_20_22] at ht
  · norm_num [parityCost,Nat.odd_iff] at h
  · omega
  · simp [no_7_20_25] at ht

theorem necessary (hp : 0<N) (hf : FitsOrder P N) :
    Table P.card (lines P).card N := by
  obtain ⟨A,-,hc,hd⟩ := presentation hp hf
  have hh := hf.count hp
  have ht := certify hp hf
  have hv := loss_spec A
  rw [hc,hd] at hv
  refine ⟨hh,by omega,?_,?_,?_,?_,?_,missing_one hp hf,?_⟩
  · intro hn hm
    by_contra! ha
    rw [hn,hm,show N=10 by omega,no_5_10_10] at ht
    contradiction
  · intro hn hm
    by_contra! ha
    rw [hn,hm] at ht
    rcases show N=14 ∨ N=15 by omega with rfl|rfl
    · simp [no_6_14_14] at ht
    · simp [no_6_14_15] at ht
  · intro hn hm
    have h := full_bound hp hf (by omega) (by rw [hm,hn];decide)
    rw [hn] at h
    by_contra! ha
    rw [hn,hm,show N=18 by omega,no_6_15_18] at ht
    contradiction
  · intro hn hm
    by_contra! ha
    rw [hn,hm,show N=18 by omega,no_7_18_18] at ht
    contradiction
  · intro hn hm
    by_contra! ha
    rw [hn,hm,show N=19 by omega,no_7_19_19] at ht
    contradiction
  intro hn hm
  have h := full_bound hp hf (by omega) (by rw [hm,hn];decide)
  rw [hn] at h
  omega

end Turn.Mask

end Directions
