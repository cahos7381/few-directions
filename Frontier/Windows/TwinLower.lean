/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.TwinBlocks

/-!
# Quadratic lower bound for a pair of atomic speeds
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*} {P : Flow Ω} {ω : Ω} {i j k x y : ℤ}
  {N T K m C : ℕ}

theorem both_counts (ha : P.Atomic ω) (i : ℤ) :
    ∃ K : ℕ, ∀ᶠ n in atTop,
      n ≤ K*(bandAt toLeft (P.speed ω) (P.speed ω i) 3 n).card ∧
      n ≤ K*(bandAt toLeft (P.speed ω) (P.speed ω i) 1 n).card ∧
      n ≤ K*(bandAt toRight (P.speed ω) (P.speed ω i) 1 n).card ∧
      n ≤ K*(bandAt toRight (P.speed ω) (P.speed ω i) 3 n).card := by
  obtain ⟨f,_,_,hp,hf⟩ := ha
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (hp i)
  let K := k+1
  have hk' : 1/(K:ℝ) < f (P.speed ω i) := by simpa [K] using hk
  have hL : Injective toLeft := fun _ _ he => Int.ofNat_inj.mp (neg_injective he)
  have hR : Injective toRight := fun _ _ he => Int.ofNat_inj.mp he
  have hK : 0 < K := Nat.succ_pos _
  exact ⟨K,(strip_count (b:=3) (by decide) hL (hf _).left hK hk').and
    ((strip_count (b:=1) (by decide) hL (hf _).left hK hk').and
      ((strip_count (b:=1) (by decide) hR (hf _).right hK hk').and
        (strip_count (b:=3) (by decide) hR (hf _).right hK hk')))⟩

theorem block_lower {X Y : Finset ℤ} {a b : ℕ}
    (hm : T ≤ 2*C*m) (ha : m ≤ a*X.card) (hb : m ≤ b*Y.card)
    (hs : X ×ˢ Y ⊆ P.exchanges ω T T) :
    T^2 ≤ ((2*C)^2*a*b)*(P.exchanges ω T T).card := by
  have hh := card_le_card hs
  rw [card_product] at hh
  calc
    T^2 ≤ (2*C*m)^2 := Nat.pow_le_pow_left hm _
    _ = (2*C)^2*(m*m) := by rw [mul_pow,sq m]
    _ ≤ (2*C)^2*(a*X.card*(b*Y.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)
    _ = (2*C)^2*a*b*(X.card*Y.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hh

theorem exchange_lower (hd : P.Travelling ω) (hs : P.Single ω) (he : P.Separated ω)
    (h₂ : ¬P.Three ω) (ha : P.Atomic ω) (hv : P.speed ω y < P.speed ω x) :
    ∃ q : ℕ, ∀ᶠ T in atTop, T^2 ≤ q*(P.exchanges ω T T).card := by
  obtain ⟨C,hC,hg⟩ := rank_gap hd hv
  have hp : 0 < C := by omega
  obtain ⟨a,ha'⟩ := both_counts ha x
  obtain ⟨b,hb'⟩ := both_counts ha y
  have ht : Tendsto (fun T : ℕ => T/C) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (C*m)] with T hn
    exact (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])
  refine ⟨(2*C)^2*a*b,?_⟩
  filter_upwards [hg,ht.eventually ha',ht.eventually hb',ht.eventually
    (eventually_ge_atTop (x.natAbs+y.natAbs+1))] with T hT h₁ h₂' h₃
  have hh : 4*(T/C) ≤ T :=
    (Nat.mul_le_mul_right _ hC).trans (Nat.mul_div_le T C)
  have hl : T ≤ 2*C*(T/C) := by
    have hr := Nat.mod_add_div T C
    have hr' := Nat.mod_lt T hp
    have hm := Nat.mul_le_mul_left C (show 1 ≤ T/C by omega)
    rw [mul_assoc]
    omega
  rcases exchange_block hd hs he h₂ hv (mem_Icc.mpr (by omega))
    (mem_Icc.mpr (by omega)) hh hT with h|h
  · exact block_lower hl h₁.1 h₂'.2.1 h
  exact block_lower hl h₁.2.2.1 h₂'.2.2.2 h

end Flow

end Directions.BandGap.Lift.Rank.Wild
