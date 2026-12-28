module

public import Directions.Conic.LoomScreen

/-!
Quantified sparsity of crossings covered by boundedly many pairs of
internally ordered teams. The crossing bound is local to each block.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers Views.Spread
variable {P A B X V U : Finset ℂ} {i j t k u p r s C D a b w q n L : ℕ} {x y z : ℂ}
    {E : Finset (ℂ × ℂ)} {F : Finset (Finset ℂ × Finset ℂ)}

theorem make_broad (hp : 0 < p) (u : ℕ) :
    ∃ r s C, Broad p r s C u := by
  let D := blockRate p
  let H := 2^20+2*factor D
  let C := D*H
  have ha : 2^20 ≤ H := Nat.le_add_right _ _
  have hb : 2*factor D ≤ H := Nat.le_add_left _ _
  obtain ⟨s,_,h₀,h₁,h₂,h₃,h₄⟩ :=
    Fixed.supply (linearLimit 6 4 (budget D)) (linearLimit 6 4 (budget C))
      (factor C*5) (2*pen p*u)
  let r := H*s
  have hg : s ≤ r := Nat.le_mul_of_pos_left _ (show 0 < H by omega)
  have h₅ : 2^20*s ≤ r := Nat.mul_le_mul_right _ ha
  have hw : Widths D r C s := by
    refine ⟨by omega,⟨by omega,by omega⟩,?_,?_,by omega⟩
    · unfold C r;rw [Nat.mul_assoc]
    unfold r
    linarith only [Nat.mul_le_mul_right s hb,Nat.zero_le (factor D*s)]
  exact ⟨r,s,C,hp,hw,h₅,h₄.trans hg⟩

def Chief (P : Finset ℂ) (D : ℕ) :=
  ∃ X ⊆ P, OnConic X ∧ P.card ≤ X.card+2*(D-1) ∧
    ∀ B ⊆ P, OnConic B → 2*D+2 < B.card → B ⊆ X

def Enclosed (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (L w : ℕ) :=
  ∀ b, Screen P (b*L) ((b+1)*L) w (slice P E L b)

theorem force_chief (hp : Regular P) (hg : 0 < a) (hd : 2 ≤ D)
    (hn : 10^27*a^11*D^5 ≤ P.card) (hb : 9000000*D^7 ≤ P.card)
    (hm : (lines P).card ≤ D*P.card)
    (h : ∃ X, Full P X ∧ P.card < 4*a*X.card) : Chief P D := by
  obtain ⟨X,hX,hc⟩ := h
  have he : P.card < 1024*a^3*X.card :=
    hc.trans_le (Nat.mul_le_mul_right _ (by
      have := Nat.le_self_pow (by decide : 3 ≠ 0) a
      omega))
  exact principal hp.gen hg hd hn hb hm hX.sub hX.conic he

theorem sparse (hd : 2 ≤ D) (hq : 0 < q) (w : ℕ) :
    ∃ L N : ℕ, 0 < L ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ E ⊆ pairs P, Enclosed P E L w → q*E.card < P.card^2 := by
  let p := 2*(D+1)*q*w+1
  have hp : 0 < p := Nat.succ_pos _
  let a := 2*q*blockRate p
  have ha : 0 < a := by unfold a blockRate;positivity
  let u := 4*a*toll (pen p)+1
  obtain ⟨r,s,C,h⟩ := make_broad hp u
  let L := blockRate p*r
  let N := 10^27*a^11*D^5 + 9000000*D^7 + L
  refine ⟨L,N,Nat.mul_pos h.pos.2.2.1 h.pos.2.1,?_⟩
  intro P hP hn hm hne E he hs
  obtain ⟨h₀,h₁,h₂⟩ := Fixed.unpack (a:=10^27*a^11*D^5) (b:=9000000*D^7) (c:=L) hn
  by_contra! hh
  exact hne (force_chief hP ha hd h₂ h₁ hm (screen_gain hP h (Nat.succ_pos _)
    (show 2*(D+1)*q*w ≤ p from Nat.le_succ _) (Nat.le_succ _)
    h₀ hm he hh hs))
end Directions.Wiring.Sectors
