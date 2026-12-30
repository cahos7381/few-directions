module

public import Addenda.Asymptotics.Focus29Excess

/-!
# A two-sided exceptional-set estimate with variable units

The greedy charging argument works on ranks. Only comparisons within a
bounded number of ranks appear inside an individual charge.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

open Steps Burst

variable {S U V : Finset ℝ} {μ d e a b : ℝ} {s : ℝ → ℝ}
    {H W C A L R M K i j : ℕ}


theorem few_excess (hC : 0 < C) (Z : ℕ)
    (hu : ∀ d ∈ U, Steady S H C (horizon H (Z*cost H C) M) (s d) d) :
    Z*(U.filter fun d => ¬CountTo S (Z*cost H C) M (s d) d).card ≤ 2*S.card := by
  let A := Z*cost H C
  let W := horizon H A M
  let X := U.filter fun d => Excess S A M (s d) d true
  let Y := U.filter fun d => Excess S A M (s d) d false
  have hs : (U.filter fun d => ¬CountTo S A M (s d) d) ⊆ X ∪ Y := by
    intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    rcases short (hu d hd).1 (hu d hd).2.1 h with h'|h'
    · exact mem_union_left _ (mem_filter.mpr ⟨hd,h'⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hd,h'⟩)
  have hl (r : ℕ) (hr : r ≤ M+1) : H+A*(r+1)+1 ≤ W := by
    have := Nat.mul_le_mul_left A (show r+1 ≤ M+2 by omega)
    unfold W horizon
    omega
  have hx : Z*X.card ≤ S.card := by
    rw [← Nat.add_zero (Z*X.card)]
    refine Burst.budget (rank S) X S.card Z ?_ 0 (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    intro d hd
    obtain ⟨hd,r,hr,y,hy,ht,h⟩ := mem_filter.mp hd
    change rank S y = rank S d+A*(r+1)+1 at h
    have hb := hl r hr
    refine ⟨rank S y,(rank_lt hy).le,by omega,?_⟩
    have hh := short_cost (U:=X.filter fun x => rank S d ≤ rank S x ∧ rank S x ≤ rank S y)
      hC (hu d hd) (fun _ h => hu _ (mem_filter.mp (mem_filter.mp h).1).1)
      (hu d hd).1 hy ((le_abs_self _).trans ht)
      (show rank S y+H ≤ rank S d+W by omega)
      (show rank S d+H ≤ rank S d+W by omega)
      (fun _ h => (mem_filter.mp h).2)
    have ht' := Nat.mul_le_mul_left Z hh
    rw [← Nat.mul_assoc] at ht'
    change Z*_ ≤ A*(r+1) at ht'
    omega
  have hy : Z*Y.card ≤ S.card := by
    rw [← Nat.add_zero (Z*Y.card)]
    let p (d : ℝ) := S.card-rank S d
    refine Burst.budget p Y S.card Z ?_ 0 (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    intro d hd
    obtain ⟨hd,r,hr,y,hy,ht,h⟩ := mem_filter.mp hd
    change rank S d = rank S y+A*(r+1)+1 at h
    have hb := hl r hr
    have h₁ := rank_lt (hu d hd).1
    have h₂ := rank_lt hy
    refine ⟨p y,Nat.sub_le _ _,by unfold p; omega,?_⟩
    have he : s d*(d-y) ≤ r := by linarith only [(abs_le.mp ht).1]
    have hh := short_cost (U:=Y.filter fun x => p d ≤ p x ∧ p x ≤ p y)
      hC (hu d hd) (fun _ h => hu _ (mem_filter.mp (mem_filter.mp h).1).1)
      hy (hu d hd).1 he
      (show rank S d+H ≤ rank S d+W by omega)
      (show rank S d+H ≤ rank S y+W by omega) (by
        intro x hx
        obtain ⟨hx,h₃,h₄⟩ := mem_filter.mp hx
        have := rank_lt (hu x (mem_filter.mp hx).1).1
        unfold p at h₃ h₄
        omega)
    have ht' := Nat.mul_le_mul_left Z hh
    rw [← Nat.mul_assoc] at ht'
    change Z*_ ≤ A*(r+1) at ht'
    change Z*_ + (S.card-rank S d) ≤ S.card-rank S y
    omega
  apply le_trans (Nat.mul_le_mul_left Z ((card_le_card hs).trans (card_union_le X Y)))
  linarith only [hx,hy]

end Directions.BandGap.Escape28.Clock.Focus
