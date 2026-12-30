/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichString

/-!
# An explicit polynomial line bound from dense additive energy
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

def degree (K : ℕ) := K*((2*(2*K^4)+1)*(2*K^4+1))

theorem alphabet_le (K : ℕ) : alphabet K (2*K^4) ≤ 2^degree K := by
  unfold alphabet degree
  rw [pow_mul,pow_mul (2^K)]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _

theorem small_difference (ha : A.Nonempty) (hk : (A-A).card ≤ K*A.card)
    (hp : 0 < K) (hl : LineBound A B) :
    A.card ≤ (2*B*K+1)^degree K := by
  have he : ∃ s : ℕ, B*K < 2^s := ⟨_,Nat.lt_two_pow_self⟩
  let r := Nat.find he
  have hr : B*K < 2^r := Nat.find_spec he
  have hu : 2^r ≤ 2*B*K+1 := by
    rcases Nat.eq_zero_or_pos r with hz|hz
    · rw [hz,pow_zero]
      omega
    have ht : 2^(r-1) ≤ B*K := le_of_not_gt (Nat.find_min he (show r-1 < r by omega))
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ r by omega),pow_succ]
    rw [mul_assoc 2 B K]
    omega
  have hs : (A-A).card ≤ (alphabet K (2*K^4))^r :=
    le_of_not_gt (fun h => hr.not_ge (exposure ha hk hp h hl))
  calc
    _ ≤ (A-A).card := card_le_card_sub_right ha
    _ ≤ _ := hs
    _ ≤ (2^degree K)^r := Nat.pow_le_pow_left (alphabet_le K) _
    _ = (2^r)^degree K := by rw [←pow_mul,←pow_mul,mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left hu _

def doubling (C : ℕ) := 4096*(2*C)^10

def power (C : ℕ) := 8*C+(2*doubling C+2)*degree (doubling C)

theorem line_positive (ha : A.Nonempty) (hl : LineBound A B) : 0 < B := by
  obtain ⟨x,hx⟩ := ha
  have h := hl {x} (singleton_subset_iff.mpr hx) (by rw [coe_singleton];exact collinear_singleton ℝ _)
  rwa [card_singleton] at h

/-- A fixed positive fraction of the trivial energy maximum forces a line
of polynomial size. The exponent is independent of the ambient line bound. -/
theorem energy_power (hl : LineBound P B) (he : P.card^3 ≤ C*Dilations.additive P) :
    P.card ≤ (B+1)^power C := by
  rcases Nat.eq_zero_or_pos P.card with hn|hn
  · exact hn.le.trans (Nat.zero_le _)
  have hc : 0 < C := Nat.pos_of_ne_zero fun h => by
    rw [h,zero_mul] at he
    exact (pow_pos hn 3).not_ge he
  have hb := line_positive (card_pos.mp hn) hl
  obtain ⟨A,hs,ha,hk⟩ := Progressions.extract hn he
  have hx : A.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at ha
    omega)
  have hh (a : ℕ) : a ≤ (B+1)^a :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have hi := small_difference (K := doubling C) hx hk (by unfold doubling;positivity) (hl.mono hs)
  have hw : 2*B*doubling C+1 ≤ (B+1)^(2*doubling C+2) := by
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right _ (hh (2*doubling C+1)))
    nlinarith
  unfold power
  rw [pow_add,pow_mul _ (2*doubling C+2)]
  exact ha.trans (Nat.mul_le_mul (hh _) (hi.trans (Nat.pow_le_pow_left hw _)))

theorem sparse_energy (hl : LineBound P B) (hn : (B+1)^power C < P.card) :
    C*Dilations.additive P < P.card^3 :=
  lt_of_not_ge (fun he => hn.not_ge (energy_power hl he))

end Directions.BandGap.Lift.Rich
