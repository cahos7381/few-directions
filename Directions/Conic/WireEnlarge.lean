module

public import Directions.Conic.WireBudget

/-!
# A large complete trace absorbs every point except a bounded number
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

variable {R T L H W D B₁ : ℕ} {I : Finset ℕ} {a₀ a₁ : ℕ × ℂ}
namespace Local

theorem size_outside (hg : General P) (hx : Full P X) (hd : 2≤D)
    (hn : 9000000*D^7≤X.card) (hm : (lines P).card≤D*X.card) :
    P.card ≤ X.card+2*(D-1) := by
  have h₁ : D≤D^7 := Nat.le_self_pow (by decide) _
  by_contra! h
  have hs := card_sdiff_add_card_eq_card hx.sub
  obtain ⟨Y,hy,he⟩ := exists_subset_card_eq (show 2*(D-1)+1≤(P \ X).card by omega)
  have hp : X ∪ Y ⊆ P := union_subset hx.sub (hy.trans sdiff_subset)
  have hc : (X ∪ Y).card=X.card+Y.card :=
    card_union_of_disjoint (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hy hj)).2 hi)
  have hl : (lines (X ∪ Y)).card ≤ D*(X ∪ Y).card := by
    apply le_trans _ (hm.trans (Nat.mul_le_mul_left D (by omega)))
    rw [card_lines,card_lines]
    exact card_le_card (codes_mono hp)
  obtain ⟨Z,hz,hx',hZ,hc'⟩ := LinearBound.improve (hg.mono hp) subset_union_left
    hx.conic hd (by omega) (by omega) hl
  obtain ⟨V,hv,ht⟩ := Observers.extend (hz.trans hp) hZ
  have hu : X=X∩V := (inter_eq_left.mpr (hx'.trans ht)).symm
  have hh : X=V := hx.same hg hv (by rw [←hu];omega)
  rw [←hh] at ht
  have := card_le_card ht
  omega

theorem promote_trace (hg : General P) (hx : Full P X) (hd : 2≤D) (ha : 0<W)
    (hX : 2*P.card≤3*W*X.card) (hn : 10^10*W^8*D^7≤P.card)
    (hm : (lines P).card≤D*P.card) : P.card≤X.card+2*(D-1) := by
  have hw : P.card≤2*W*X.card := by linarith only [hX,Nat.zero_le (W*X.card)]
  have hh : 9000000*(2*W*D)^7≤X.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*W by positivity)
    linarith only [hw,hn,Nat.zero_le (W^8*D^7)]
  have hs := size_outside hg hx
    (show 2≤2*W*D by nlinarith) hh ((hm.trans (Nat.mul_le_mul_left D hw)).trans_eq (by ring))
  have h₁ : D≤2*W*D := Nat.le_mul_of_pos_left _ (by omega)
  have h₂ := Nat.le_self_pow (by decide : 7≠0) (2*W*D)
  have h₃ := card_le_card hx.sub
  obtain ⟨Y,hy,hz,hq,he⟩ := LinearBound.improve hg hx.sub hx.conic hd
    (by omega) (by have := Nat.pow_le_pow_left h₁ 7;omega) hm
  obtain ⟨V,hv,ht⟩ := Observers.extend hy hq
  have hu : X=X∩V := (inter_eq_left.mpr (hz.trans ht)).symm
  have ho : X=V := hx.same hg hv (by rw [←hu];omega)
  rw [←ho] at ht
  have := card_le_card ht
  omega

end Local

end Wiring

end Directions
