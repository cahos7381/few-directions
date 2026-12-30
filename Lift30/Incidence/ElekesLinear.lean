/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ElekesPairs
public import Directions.NearMinimum.LinearPrincipal
public import Directions.Conic.LoomSparse

/-!
# Passing from a positive fraction in general position to an arbitrary set
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Wiring.Sectors

def LinearChief : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
    (lines P).card ≤ D*P.card → Chief P D

def ArbitraryChief (P : Finset ℂ) (D : ℕ) : Prop :=
  ∃ A ⊆ P, General A ∧ OnConic A ∧ P.card ≤ A.card+(2*D-1) ∧
    ∀ U ⊆ P, OnConic U → 2*D+3 < U.card → U ⊆ A

variable {D J n x a v : ℕ} {P X : Finset ℂ}

theorem seventh_from_fraction (hj : 0 < J) (hx : n ≤ J*x)
    (hl : J*(4*(D*J)) ≤ n)
    (ha : x ≤ a + 2*(D*J-1)) (hv : a ≤ 2*v) (hn : 0 < n)
    (ht : 7*10^29*((D+1)/2)^9*(4*J)^7 ≤ n) :
    7*10^29*((D+1)/2)^9*n^5 ≤ v^7 := by
  have h₁ := Nat.le_of_mul_le_mul_left (hl.trans hx) hj
  have h₂ : x ≤ 4*v := by omega
  have h₃ : n ≤ (4*J)*v := hx.trans (by rw [mul_comm 4 J,mul_assoc]; exact Nat.mul_le_mul_left _ h₂)
  have hp := Nat.pow_le_pow_left h₃ 7
  rw [mul_pow] at hp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (4*J)^7 by positivity)
  refine le_trans ?_ hp
  rw [← mul_assoc,mul_comm ((4*J)^7)]
  refine (Nat.mul_le_mul_right _ ht).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right hn (by decide)

theorem LinearChief.dense (h : LinearChief) (hd : 2 ≤ D) (hj : 0 < J) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → (lines P).card ≤ D*P.card →
      ∀ X ⊆ P, General X → P.card ≤ J*X.card → ArbitraryChief P D := by
  have hD : D ≤ D*J := Nat.le_mul_of_pos_right _ hj
  obtain ⟨M,hM⟩ := h (D*J) (hd.trans hD)
  let K := 7*10^29*((D+1)/2)^9*(4*J)^7
  refine ⟨J*(M+4*(D*J)+5)+9000000*D^7+K+1,?_⟩
  intro P hn hm X hs hg hx
  have hh : J*(M+4*(D*J)+5) ≤ P.card := by omega
  have hu := Nat.le_of_mul_le_mul_left (hh.trans hx) hj
  have hb : (lines X).card ≤ D*J*X.card := by
    have hm' : (lines X).card ≤ (lines P).card := by
      rw [card_lines,card_lines]
      exact card_le_card (codes_mono hs)
    rw [mul_assoc]
    exact hm'.trans (hm.trans (Nat.mul_le_mul_left _ hx))
  obtain ⟨A,hA,he,ha,_⟩ := hM X hg (by omega) hb
  obtain ⟨V,hV,hv,ht⟩ := Views.half_conic (hg.mono hA) (by omega) he
  have hl : J*(4*(D*J)) ≤ P.card := (Nat.mul_le_mul_left J (by omega)).trans hh
  have hk : K ≤ P.card := by omega
  have ht' := seventh_from_fraction hj hx hl ha hv (by omega) hk
  obtain ⟨B,hB,hg',he',hb',hu'⟩ := LinearBound.arbitrary hd (hV.trans (hA.trans hs))
    ht (by omega) hm ht'
  exact ⟨B,hB,hg',he',by omega,hu'⟩

theorem LinearChief.packing (h : LinearChief) (hd : 2 ≤ D) (hj : 0 < J) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → (lines P).card ≤ D*P.card →
      ArbitraryChief P D ∨
      ∃ T, TriplePacking P T ∧ J*(P.card-3*T.card) < P.card := by
  obtain ⟨N,hN⟩ := h.dense hd hj
  refine ⟨N,?_⟩
  intro P hn hm
  obtain ⟨T,hT,A,hA,hg,he⟩ := pack_triples P
  rcases le_or_gt P.card (J*A.card) with hx | hx
  · exact Or.inl (hN P hn hm A hA hg hx)
  exact Or.inr ⟨T,hT,by rwa [show P.card-3*T.card=A.card by omega]⟩

end Directions.BandGap.Lift

