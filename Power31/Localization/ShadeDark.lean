/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShadeTags

/-!
# Few pairs inside a dense general-position trace can remain unlit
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


def remainder (J t : ℕ) := (2*(5024*J)*t)^2

theorem ink_or_tagged (hf : Full P X) (hg : General X) (hq : Q ⊆ P) (hj : 0 < J)
    (t : ℕ) (E : Finset (ℂ × ℂ)) :
    (E ∩ seen Q X J).card ≤ remainder J t+(E ∩ tagged J t Q).card := by
  by_cases h : t ≤ (picked Q (Q ∩ X) (5024*J)).card
  · apply le_trans _ (Nat.le_add_left ..)
    apply card_le_card
    intro e he
    obtain ⟨he,hx⟩ := mem_inter.mp he
    exact mem_inter.mpr ⟨he,mem_gpTagged.mpr
      ⟨_,full_restrict hf hq,hg.mono inter_subset_right,h,mem_product.mp hx⟩⟩
  have hm := (marks_le Q (Q ∩ X) (by positivity : 0 < 5024*J)).trans
    (Nat.mul_le_mul_left _ (le_of_not_ge h))
  apply le_trans _ (Nat.le_add_right ..)
  apply (card_le_card inter_subset_right).trans
  rw [seen,card_product,←sq]
  exact Nat.pow_le_pow_left hm _

theorem weight_upper (hf : Full P X) (hg : General X) (hj : 0 < J)
    (he : E ⊆ P ×ˢ P) (hd : Disjoint E (lit P J t)) :
    rate J*weight P E (fun Q => seen Q X J) ≤
      P.powerset.card*(rate J*remainder J t)+P.powerset.card*E.card := by
  have hh := sum_le_sum (s:=P.powerset) fun Q h => ink_or_tagged hf hg (mem_powerset.mp h) hj t E
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hh
  apply (Nat.mul_le_mul_left _ hh).trans
  rw [mul_add,mul_left_comm (rate J) P.powerset.card]
  exact Nat.add_le_add_left (rate_upper he hd) _

theorem dark (hc : Rank.Projection.Clean P) (hf : Full P X) (hg : General X) (hj : 0 < J)
    (hw : Within P U i r m) (he : E ⊆ (U ∩ X) ×ˢ (U ∩ X)) (hd : Disjoint E (lit P J t)) :
    E.card ≤ 2*cost m J+rate J*remainder J t := by
  have hp : E ⊆ P ×ˢ P := he.trans (product_subset_product
    (inter_subset_left.trans hw.1) (inter_subset_left.trans hw.1))
  have h₁ := Nat.mul_le_mul_left 2 (seen_total hc hf hj hw he)
  rw [mul_add,←mul_assoc 2 (2^(2*J)),←rate] at h₁
  have h₂ := h₁.trans (Nat.add_le_add_left (weight_upper hf hg hj hp hd) _)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < P.powerset.card by rw [card_powerset];positivity)
  rw [mul_add,mul_left_comm P.powerset.card 2]
  omega

theorem cost_bound (_hj : 0 < J) (hs : J ≤ S) (D : ℕ) :
    J*cost (D*S) J ≤ (D+1)^2*20102*S^2 := by
  have hb := bins_size (D:=D) (n:=D*S) le_rfl hs
  calc
    J*cost (D*S) J = 20102*((bins (D*S) J).card*J)^2 := by unfold cost;ring
    _ ≤ 20102*((D+1)*S)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = _ := by ring

theorem dark_small (hc : Rank.Projection.Clean P) (hf : Full P X)
    (hg : General X) (hj : 0 < J) (hs : J ≤ S)
    (hb : q*(2*((D+1)^2*20102)) ≤ J)
    (ht : q*(rate J*remainder J t) ≤ S^2)
    (hw : Within P U i r (D*S)) (he : E ⊆ (U ∩ X) ×ˢ (U ∩ X))
    (hd : Disjoint E (lit P J t)) :
    q*E.card ≤ 2*S^2 := by
  have h₁ : q*(2*cost (D*S) J) ≤ S^2 := by
    apply Nat.le_of_mul_le_mul_left _ hj
    calc
      J*(q*(2*cost (D*S) J)) = q*(2*(J*cost (D*S) J)) := by ring
      _ ≤ q*(2*((D+1)^2*20102*S^2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cost_bound hj hs D))
      _ = q*(2*((D+1)^2*20102))*S^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hb
  apply (Nat.mul_le_mul_left q (dark hc hf hg hj hw he hd)).trans
  rw [mul_add,two_mul (S^2)]
  exact Nat.add_le_add h₁ ht

end Directions.BandGap.Lift.Shelves
