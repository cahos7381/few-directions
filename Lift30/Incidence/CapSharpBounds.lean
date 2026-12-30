/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpBudget

/-!
# Lower counts for maximal families of exceptional pairs
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound Trim
variable {P A : Finset ℂ} {h k e : ℕ}

def parityGain (h k : ℕ) := if 4 ∣ h then 0 else 2*k*(k-1)

theorem gain_eq (hk : 1 ≤ k) (h : ℕ) :
    parityGain h k + crossCost h*k^2 + 26*k = 26*k^2 + crossCost h*k := by
  unfold parityGain crossCost
  split
  · ring
  have ht : k-1+1=k := by omega
  linarith only [congrArg (k*·) ht]

namespace Normal

theorem balance (g : Normal P A (k+1) h e) :
    h + k*(both A).card + (k+1)*(2*k+e) =
       (k+1)*P.card + (roots h \ A).card + k*imbalance A := by
  have he := g.size
  rw [Nat.add_sub_cancel] at he
  have hs := card_le_card (show A ⊆ both A from subset_union_left)
  have ht := card_sdiff_add_card_eq_card g.extreme.layer.sub
  rw [card_roots g.extreme.pos] at ht
  have hb : A.card + imbalance A = (both A).card := Nat.add_sub_of_le hs
  linarith only [ht,congrArg (k*·) hb,congrArg ((k+1)*·) he]

theorem cap_lower (g : Normal P A (k+1) h e) (hb : LineBound (insert 0 P) 3) :
    (k+1)*P.card + (roots h \ A).card + k*imbalance A + 12*k + parityGain h k ≤
      (lines P).card + 28*k^2 + (k+1)*e := by
  obtain ⟨I,i⟩ := g.layer.poles
  have hk : 1 ≤ k := by have := g.layer.two;omega
  linarith only [g.balance,g.coverage i,g.cap_sum hb i,gain_eq hk h]

theorem gp_lower (g : Normal P A (k+1) h 0) (hg : General P) (hk : 2 ≤ k) :
    (k+1)*P.card + (k-1)*imbalance A + 12*k + 12 + parityGain h k ≤
      (lines P).card + 28*k^2 := by
  obtain ⟨I,i⟩ := g.layer.poles
  have he : k-1+1=k := by omega
  linarith only [g.balance,g.coverage i,g.gp_sum hg hk i,gain_eq (by omega : 1 ≤ k) h,
    congrArg (· * imbalance A) he]

end Normal

/-- No conic contains more than n-2k-1 points, and every line contains at most three. -/
theorem lower_three (ha : ArbitraryChief P (k+1)) (hk : 1 ≤ k)
    (hn : 9000000*(k+1)^7 ≤ P.card) (hm : (lines P).card ≤ (k+1)*P.card)
    (hb : LineBound P 3)
    (he : ∀ A ⊆ P, OnConic A → A.card + 2*k + 1 ≤ P.card) :
    (k+1)*P.card + 12*k + (k+1)*((P.card-1)%2) ≤
      (lines P).card + 28*k^2 + (k+1) := by
  obtain ⟨F,A,h,g⟩ := normalize ha (by omega) hn hm (Or.inr rfl)
    (by rw [Nat.add_sub_cancel];exact he)
  have hz := g.center.mpr rfl
  have hv := hb.image_affine F
  have hc := g.cap_lower (by rwa [insert_eq_of_mem hz])
  have hs := g.size
  rw [card_image_of_injective _ F.injective,Nat.add_sub_cancel] at hs
  rw [card_lines_affine,card_image_of_injective _ F.injective] at hc
  have hr : (P.card-1)%2 = A.card%2 := by omega
  rw [hr]
  linarith only [hc,g.parity.2,Nat.mul_le_mul_left k g.parity.1,Nat.zero_le (parityGain h k)]

/-- In general position, with at least two pairs, charging the holes of the
polygon against two different fans saves an additional twelve directions. -/
theorem lower_gp (ha : ArbitraryChief P (k+1)) (hk : 2 ≤ k)
    (hn : 9000000*(k+1)^7 ≤ P.card) (hm : (lines P).card ≤ (k+1)*P.card)
    (hg : General P)
    (he : ∀ A ⊆ P, OnConic A → A.card + 2*k ≤ P.card) :
    (k+1)*P.card + 12*k + 12 + (k-1)*(P.card%2) ≤
      (lines P).card + 28*k^2 := by
  obtain ⟨F,A,h,g⟩ := normalize ha (by omega) hn hm (e:=0) (Or.inl ⟨rfl,hg⟩)
    (by rw [Nat.add_sub_cancel];exact he)
  have hc := g.gp_lower (hg.image_affine F) hk
  have hs := g.size
  rw [card_image_of_injective _ F.injective,Nat.add_sub_cancel] at hs
  rw [card_lines_affine,card_image_of_injective _ F.injective] at hc
  have hr : P.card%2 = A.card%2 := by omega
  rw [hr]
  linarith only [hc,Nat.mul_le_mul_left (k-1) g.parity.1,Nat.zero_le (parityGain h k)]

end Directions.BandGap.Lift.CapSharp
