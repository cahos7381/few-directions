module

public import Directions.Occupancy.RichFraction
public import Directions.Conic.DuoCommon

/-!
# Converting a richer convex sample into a convex third
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}


variable {D : Finset ℝ} {P S O X Y Z : Finset ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}
    {a : Scene S P D} {b : Table I R n q}
    {C o V p' r s w m c d J K M N W j' s' v x y t g α β γ μ : ℕ}

namespace Rich


open Third
namespace Input

variable (g' : Input s α β c)
variable {P Q O V : Finset ℂ} {D : ℕ}
include g'

theorem large (hc : 0 < C) (hv : v ≤ n) (hn : 0 < n)
    (ht : wide s α β c C n v) : 10^30*C^6 ≤ n := by
  have hl := (g'.enough hc hn hv (show v ≤ 3*v by omega) ht).coarse
  have hx := Nat.pow_le_pow_left (Nat.mul_le_mul_left (divisor C) g'.min) 2
  unfold divisor at *
  linarith only [hx,hl,hv]

theorem room (hc : 0 < C) (hv : v ≤ n) (hn : 0 < n)
    (ht : wide s α β c C n v) (hk : n ≤ 3*k) :
    7*10^29*C^9*n^5 ≤ k^7 := by
  have hs : 3^7*(7*10^29*C^9) ≤ n^2 := by
    linarith only [Nat.pow_le_pow_left (g'.large hc hv hn ht) 2,
      Nat.pow_le_pow_right hc (by decide : 9 ≤ 12),Nat.zero_le (C^9)]
  linarith only [Nat.mul_le_mul_right (n^5) hs,Nat.pow_le_pow_left hk 7]

theorem third (hc : 0 < C) (hn : 10 ≤ O.card) (hs : V.card ≤ O.card)
    (hv : ∀ x ∈ V, Vertex V x)
    (hm : (crossCodes V O).card ≤ 2*C*O.card)
    (ht : wide s α β c C O.card V.card) :
    ∃ U ⊆ O, (∀ x ∈ U, Vertex U x) ∧ 7*10^29*C^9*O.card^5 ≤ U.card^7 := by
  obtain ⟨A,hA,W,_,hg,he,_,ha⟩ := g'.cross hc (by omega) hm hs hv ht
  obtain ⟨U,hU,hu,hv'⟩ := half_conic (hg.mono subset_union_left) (by omega : 5 ≤ A.card)
    (Duo.restrict he subset_union_left)
  exact ⟨U,hU.trans hA,hv',g'.room hc hs (by omega) ht (by omega)⟩

theorem single (hd : 2 ≤ D) (hn : 9000000*D^7 ≤ P.card) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, Vertex V x) (hm : (lines P).card ≤ D*P.card)
    (ht : wide s α β c ((D+1)/2) P.card V.card) :
    ∃ U ⊆ P, (∀ x ∈ U, Vertex U x) ∧ 7*10^29*((D+1)/2)^9*P.card^5 ≤ U.card^7 := by
  have h₁ := Nat.one_le_pow 7 D (by omega)
  exact g'.third (by omega) (by omega) (card_le_card hs) hv
    ((cross_le hs (Subset.refl _)).trans (hm.trans
      (Nat.mul_le_mul_right _ (show D ≤ 2*((D+1)/2) by omega)))) ht

theorem joint (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hs : V ⊆ P)
    (hv : ∀ x ∈ V, Vertex V x) (hm : (crossCodes P Q).card ≤ D*n)
    (ht : wide s α β c ((D+1)/2) n V.card) :
    ∃ U ⊆ P, (∀ x ∈ U, Vertex U x) ∧ 7*10^29*((D+1)/2)^9*n^5 ≤ U.card^7 := by
  have h₀ := Duo.small_enough hd hn
  have h₁ := Nat.one_le_pow 2 D (by omega)
  have h₂ := hm.trans (Nat.mul_le_mul_right n (show D ≤ 2*((D+1)/2) by omega))
  obtain ⟨B,hB,hv',ht'⟩ := g'.third (by omega : 0 < (D+1)/2) (by omega : 10 ≤ Q.card)
    (by rw [hq,←hp];exact card_le_card hs) hv
    ((card_le_card (Duo.part hs (Subset.refl Q))).trans (by rwa [hq])) (by rwa [hq])
  obtain ⟨A,hA,W,_,hg,he,_,ha⟩ := two_thirds_cross (by omega : 0 < (D+1)/2)
    (by omega : 0 < P.card)
    ((card_le_card (Duo.part hB (Subset.refl P))).trans (by rwa [Duo.swap Q P,hp]))
    (by rw [hp,←hq];exact card_le_card hB) hv' (by rwa [hp,←hq])
  obtain ⟨U,hU,hu,hv''⟩ := half_conic (hg.mono subset_union_left) (by omega : 5 ≤ A.card)
    (Duo.restrict he subset_union_left)
  exact ⟨U,hU.trans hA,hv'',Duo.room hd hn (by omega)⟩


end Input

end Rich

end Views

end Directions
