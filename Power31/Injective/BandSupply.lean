/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.BandExceptions

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {R : ℝ} {A N : ℕ}

abbrev count (N n : ℕ) := n/N

structure Local (x : State B) (L R : ℝ) (A N d K n : ℕ) : Prop where
  ranges : Ranges x L R A n
  seen : Seen x L n
  starts : K ≤ n
  enough : N ≤ n
  narrow : (tags x L R A n d K).card ≤ count N n
  few : 8*(d+1)*(bad (core x L R A n) (tags x L R A n d K) (count N n)).card < count N n

theorem count_pos (hN : 0 < N) (hn : N ≤ n) : 0 < count N n := Nat.div_pos hn hN

theorem count_low (hN : 0 < N) (hn : N ≤ n) : n ≤ 2*N*count N n := by
  have h₁ : N ≤ N*(n/N) := Nat.le_mul_of_pos_right _ (Nat.div_pos hn hN)
  have h₂ := Nat.mod_lt n hN
  have h₃ := Nat.mod_add_div n N
  unfold count
  linarith only [h₁,h₂,h₃]

theorem supply (hx : Drawn x) (ha : Adequate x L) (hs : Column.Steady L x)
    (R : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ A d K : ℕ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, Local x L R A N d K n := by
  obtain ⟨A,hA,hb⟩ := bounds hx.toAnchored ha.pos R
  let D := (2*N)^2
  obtain ⟨q,hq⟩ := small_moment (L:=L) hx A D hA
  let s := q + 2*N + 16*D
  obtain ⟨d,K,hk⟩ := hs.budget A s hA
  refine ⟨A,d,K,hA,?_⟩
  filter_upwards [hb,hq,hk,seen hx.toAnchored ha,eventually_ge_atTop K,eventually_ge_atTop N]
    with n hn hq' hs' hv he hf
  have ht : (tags x L R A n d K).card ≤ count N n := by
    apply (Nat.le_div_iff_mul_le hN).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (show N ≤ s by unfold s;omega)).trans (bound_tags hs')
  refine ⟨hn,hv,he,hf,ht,?_⟩
  let P := core x L R A n
  let J := tags x L R A n d K
  let m := count N n
  have hm : 0 < m := count_pos hN hf
  have hd : 0 < D := by unfold D; positivity
  have h₁ : n^2 ≤ D*m^2 := by
    unfold D
    rw [←mul_pow]
    exact Nat.pow_le_pow_left (count_low hN hf) _
  have h₂ : s*(d+1)*mass P J ≤ n^2 := bound_mass hx hn hs'
  have h₃ : q*mass P J ≤ n^2 :=
    (Nat.mul_le_mul_right _ ((show q ≤ s by unfold s; omega).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos d)))).trans h₂
  have h₄ : D*moment P J ≤ n^2 := hq' P (fun _ hp => core_axis hp) J h₃
  have h₅ := bad_small hx (Nat.le_of_mul_le_mul_left (h₄.trans h₁) hd)
  have h₆ : 16*D*(d+1)*(m*(bad P J m).card) ≤ D*m^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (show 16*D ≤ s by unfold s; omega)) h₅).trans
      (h₂.trans h₁)
  change 8*(d+1)*(bad P J m).card < m
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (D*m))
  have h₇ : 0 < D*m^2 := by positivity
  linarith only [h₆,h₇]

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
