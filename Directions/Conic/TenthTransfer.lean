module

public import Directions.Conic.DuoCommon
public import Directions.Occupancy.TenthFraction

/-!
# Reusing the structural results after extracting a convex third
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Third Corners

namespace Tenth

variable {P Q O V : Finset ℂ} {n D C k v : ℕ}

theorem room (hc : 0 < C) (hv : v ≤ n) (hn : 0 < n)
    (ht : 2*10^93*C^14*n^7 ≤ v^10) (hk : n ≤ 3*k) :
    7*10^29*C^9*n^5 ≤ k^7 := by
  have hl : 2*10^93*C^14 ≤ n^3 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hn 7)
    linarith only [ht,Nat.pow_le_pow_left hv 10]
  have hs : 3^7*(7*10^29*C^9) ≤ n^2 := by
    apply monotone_pow (by decide : 3 ≠ 0)
    linarith only [Nat.pow_le_pow_left hl 2,Nat.pow_le_pow_right hc (by decide : 27 ≤ 28),
      Nat.zero_le (C^27)]
  linarith only [Nat.mul_le_mul_right (n^5) hs,Nat.pow_le_pow_left hk 7]

theorem third (hc : 0 < C) (hn : 10 ≤ O.card) (hs : V.card ≤ O.card)
    (hv : ∀ x ∈ V, Vertex V x)
    (hm : (crossCodes V O).card ≤ 2*C*O.card)
    (ht : 2*10^93*C^14*O.card^7 ≤ V.card^10) :
    ∃ U ⊆ O, (∀ x ∈ U, Vertex U x) ∧ 7*10^29*C^9*O.card^5 ≤ U.card^7 := by
  obtain ⟨A,hA,W,_,hg,he,_,ha⟩ := two_thirds_cross_tenth hc (by omega) hm hs hv ht
  obtain ⟨U,hU,hu,hv'⟩ := half_conic (hg.mono subset_union_left) (by omega : 5 ≤ A.card)
    (Duo.restrict he subset_union_left)
  exact ⟨U,hU.trans hA,hv',room hc hs (by omega) ht (by omega)⟩

theorem single (hd : 2 ≤ D) (hn : 9000000*D^7 ≤ P.card) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, Vertex V x) (hm : (lines P).card ≤ D*P.card)
    (ht : 2*10^93*((D+1)/2)^14*P.card^7 ≤ V.card^10) :
    ∃ U ⊆ P, (∀ x ∈ U, Vertex U x) ∧ 7*10^29*((D+1)/2)^9*P.card^5 ≤ U.card^7 := by
  have h₁ := Nat.one_le_pow 7 D (by omega)
  exact third (by omega) (by omega) (card_le_card hs) hv
    ((cross_le hs (Subset.refl _)).trans (hm.trans
      (Nat.mul_le_mul_right _ (show D ≤ 2*((D+1)/2) by omega)))) ht

theorem joint (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, Vertex V x) (hm : (crossCodes P Q).card ≤ D*n)
    (ht : 2*10^93*((D+1)/2)^14*n^7 ≤ V.card^10) :
    ∃ U ⊆ P, (∀ x ∈ U, Vertex U x) ∧ 7*10^29*((D+1)/2)^9*n^5 ≤ U.card^7 := by
  have h₀ := Duo.small_enough hd hn
  have h₁ := Nat.one_le_pow 2 D (by omega)
  have h₂ := hm.trans (Nat.mul_le_mul_right n (show D ≤ 2*((D+1)/2) by omega))
  obtain ⟨B,hB,hv',ht'⟩ := third (by omega : 0 < (D+1)/2) (by omega : 10 ≤ Q.card)
    (by rw [hq,←hp];exact card_le_card hs) hv
    ((card_le_card (Duo.part hs (Subset.refl Q))).trans (by rwa [hq])) (by rwa [hq])
  obtain ⟨A,hA,W,_,hg,he,_,ha⟩ := two_thirds_cross (by omega : 0 < (D+1)/2)
    (by omega : 0 < P.card)
    ((card_le_card (Duo.part hB (Subset.refl P))).trans (by rwa [Duo.swap Q P,hp]))
    (by rw [hp,←hq];exact card_le_card hB) hv' (by rwa [hp,←hq])
  obtain ⟨U,hU,hu,hv''⟩ := half_conic (hg.mono subset_union_left) (by omega : 5 ≤ A.card)
    (Duo.restrict he subset_union_left)
  exact ⟨U,hU.trans hA,hv'',Duo.room hd hn (by omega)⟩

end Tenth

end Views

end Directions
