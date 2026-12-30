/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketTwins

/-!
# Short windows from long lines or repeated parallel observations
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

open Bands

variable {P : Flow Ω} {ω : Ω} {N R M T L J l B C H K : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}
  {x y z u v t : ℤ}

theorem patch_of_pencils (hd : P.Travelling ω) (hr : P.Regular ω N R M l x y)
    (hx : P.ShortTriple ω Q N R x) (hy : P.ShortTriple ω Q N R y) :
    P.Patch ω Q N M l x y := by
  obtain ⟨X,hX,hx,hc,_⟩ := hx
  obtain ⟨Y,hY,hy,h₁,h₂⟩ := hy
  obtain ⟨u,hu,hne⟩ := exists_mem_ne (s:=X) (a:=x) (by omega)
  obtain ⟨hu,hux,hu'⟩ := mem_filter.mp (hX hu)
  refine ⟨u,hu,hne,hux,hd.stays (hux.trans_ne hr.1)
    (hr.2.1 hux rfl hu' (by simp)),Or.inr ?_,hr.2.2 hux hu'⟩
  refine ⟨Y,hY.trans (filter_subset ..),hy,h₁,h₂,?_⟩
  intro v hv
  obtain ⟨_,hvy,hv'⟩ := mem_filter.mp (hY hv)
  exact ⟨hvy,hd.stays (hr.1.trans_eq hvy.symm) (hr.2.1 rfl hvy (by simp) hv'),
    hd.stays (hux.trans_ne (hr.1.trans_eq hvy.symm)) (hr.2.1 hux hvy hu' hv')⟩

theorem uncovered_bound (hd : P.Travelling ω) (hB : C*B<T) (Q : ℤ → ℂ)
    (L N H K R M l : ℕ) :
    (P.uncovered ω Q L N T M l).card ≤
      (P.unpaired ω Q L N T H K C B).card + (P.rough ω L N T R M l).card +
      ((P.untwinned ω Q L N T R M l B).card +
        2*(P.missed ω Q N R B).card*(Tail.axis N).card) := by
  let U := P.unpaired ω Q L N T H K C B
  let W := P.rough ω L N T R M l
  let V := P.untwinned ω Q L N T R M l B
  let X := P.missed ω Q N R B
  let Y := Tail.axis N
  have hs : P.uncovered ω Q L N T M l ⊆ (U ∪ W) ∪ (V ∪ ((X ×ˢ Y) ∪ (Y ×ˢ X))) := by
    rintro ⟨x,y⟩ h
    obtain ⟨h,hn⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp h).1
    by_cases hu : P.Matched ω Q L N T H K C B x y
    · by_cases hw : P.Regular ω N R M l x y
      · apply mem_union_right
        rcases hu with ⟨h₁,h₂⟩|hu
        · apply mem_union_right
          by_cases hh : P.ShortTriple ω Q N R x
          · have hy' : ¬P.ShortTriple ω Q N R y :=
              fun hr => hn (patch_of_pencils hd hw hh hr)
            exact mem_union_right _ (mem_product.mpr ⟨hx,mem_filter.mpr ⟨hy,h₂,hy'⟩⟩)
          exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx,h₁,hh⟩,hy⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨h,hw,hn,coupled_crowd hu hB⟩)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,hw⟩))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,hu⟩))
  apply ((card_le_card hs).trans (card_union_le ..)).trans
  apply Nat.add_le_add (card_union_le ..)
  apply (card_union_le ..).trans
  apply Nat.add_le_add le_rfl
  apply (card_union_le ..).trans
  rw [card_product,card_product,mul_comm Y.card,two_mul,add_mul]

theorem bills {E F A Z d a b : ℕ} (ht : 0<T) (hb : T ≤ d*B)
    (ha : A ≤ a*T) (hz : R*Z ≤ b*T) (he : E*B ≤ A^2*Z) (hf : F*B^2 ≤ A^2*(2*Z)) :
    R*(E+2*F*A) ≤ (d*a^2*b + 4*d^2*a^3*b)*T^2 := by
  have h₁ : R*E ≤ d*a^2*b*T^2 := by
    apply Nat.le_of_mul_le_mul_right _ ht
    calc
      _ ≤ R*E*(d*B) := Nat.mul_le_mul_left _ hb
      _ = d*R*(E*B) := by ring
      _ ≤ d*R*(A^2*Z) := Nat.mul_le_mul_left _ he
      _ = d*A^2*(R*Z) := by ring
      _ ≤ d*(a*T)^2*(b*T) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)) hz
      _ = _ := by ring
  have h₂ : R*F ≤ 2*d^2*a^2*b*T := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos ht 2)
    calc
      _ ≤ R*F*(d*B)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
      _ = d^2*R*(F*B^2) := by ring
      _ ≤ d^2*R*(A^2*(2*Z)) := Nat.mul_le_mul_left _ hf
      _ = 2*d^2*A^2*(R*Z) := by ring
      _ ≤ 2*d^2*(a*T)^2*(b*T) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)) hz
      _ = _ := by ring
  linarith only [h₁,Nat.mul_le_mul h₂ ha]

theorem fair_cut {T : ℕ} (C : ℕ) (ht : C+1 ≤ T) :
    C*(T/(C+1)) < T ∧ T ≤ 2*(C+1)*(T/(C+1)) := by
  have hm := Nat.mul_div_le T (C+1)
  have hd := Nat.mod_add_div T (C+1)
  have hp := Nat.mod_lt T (Nat.succ_pos C)
  have hh : 1 ≤ T/(C+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos C)).mpr (by simpa)
  constructor
  · linarith
  linarith [Nat.mul_le_mul_left (C+1) hh]

end Flow

end Directions.BandGap.Lift.Rank.Wild
