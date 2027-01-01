/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShadeWeight

/-!
# Few pairs have a noticeable probability of being marked together
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Wiring.Sectors Rank.Projection Angles Observers CapMarks
open _root_.Directions.BandGap.Lift.Duo
variable {Q T X Y A A₁ A₂ : Finset ℂ} {r : ℤ} {J F m l w : ℕ}
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


def rate (J : ℕ) := 2*2^(2*J)

def tagged (J t : ℕ) (Q : Finset ℂ) := gpTagged Q (5024*J) t

def lit (P : Finset ℂ) (J t : ℕ) :=
  (P ×ˢ P).filter fun e =>
    P.powerset.card ≤ rate J*(P.powerset.filter fun Q => e ∈ tagged J t Q).card

theorem tagged_sub (J t : ℕ) (Q : Finset ℂ) :
    tagged J t Q ⊆ Q ×ˢ Q := by
  rintro ⟨x,y⟩ he
  obtain ⟨X,hf,_,_,hx,hy⟩ := mem_gpTagged.mp he
  exact mem_product.mpr ⟨hf.sub (marks_sub _ _ _ hx),hf.sub (marks_sub _ _ _ hy)⟩

theorem rate_lower (P : Finset ℂ) (J t : ℕ) :
    P.powerset.card*(lit P J t).card ≤ rate J*weight P (lit P J t) (tagged J t) := by
  rw [weight_eq,mul_sum]
  conv_lhs => rw [mul_comm,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun _ h => (mem_filter.mp h).2

theorem rate_upper (he : E ⊆ P ×ˢ P) (hd : Disjoint E (lit P J t)) :
    rate J*weight P E (tagged J t) ≤ P.powerset.card*E.card := by
  rw [weight_eq,mul_sum]
  conv_rhs => rw [mul_comm,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro e hh
  exact le_of_not_ge fun h =>
    disjoint_left.mp hd hh (mem_filter.mpr ⟨he hh,h⟩)

theorem sampled_small (hc : Rank.Projection.Clean P) (hj : 0 < J) (hq : Q ⊆ P)
    (ht : 4*C*toll (5024*J) < t) (hg : SmallTraces P P.card (4*C^2)) :
    C*(tagged J t Q).card ≤ P.card^2 := by
  have h₀ := card_le_card hq
  rcases le_or_gt (C*Q.card) P.card with h|h
  · have hp := card_le_card (tagged_sub J t Q)
    rw [card_product] at hp
    exact (Nat.mul_le_mul_left C hp).trans (by
      rw [←mul_assoc,sq];exact Nat.mul_le_mul h h₀)
  have hm (X) (hf : Full Q X) (hx : General X) : 4*C*X.card ≤ Q.card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero fun he => by
      rw [he,zero_mul] at h;omega : 0 < C)
    have h₁ := hg _ (hf.sub.trans hq) hx hf.conic
    rw [show C*(4*C*X.card) = 4*C^2*X.card by ring]
    exact h₁.le.trans h.le
  have hn : 0 < Q.card := Nat.pos_of_ne_zero fun he => by rw [he,mul_zero] at h;omega
  exact (gp_small (hc.sep.mono (coe_subset.mpr hq)) hn (by positivity : 0 < 5024*J)
    (by omega : 0 < t) ht.le hm).le.trans (Nat.pow_le_pow_left h₀ _)

theorem lit_small (hc : Rank.Projection.Clean P) (hj : 0 < J)
    (ht : 4*(q*rate J)*toll (5024*J) < t)
    (hg : SmallTraces P P.card (4*(q*rate J)^2)) :
    q*(lit P J t).card ≤ P.card^2 := by
  have hh (Q) (h : Q ∈ P.powerset) :
      q*rate J*(lit P J t ∩ tagged J t Q).card ≤ P.card^2 :=
    (Nat.mul_le_mul_left _ (card_le_card inter_subset_right)).trans
      (sampled_small hc hj (mem_powerset.mp h) ht hg)
  have h₁ := sum_le_sum hh
  rw [←mul_sum,sum_const,smul_eq_mul] at h₁
  apply Nat.le_of_mul_le_mul_left _ (show 0 < P.powerset.card by rw [card_powerset];positivity)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left q (rate_lower P J t)).trans (by rw [←mul_assoc];exact h₁)

end Directions.BandGap.Lift.Shelves
