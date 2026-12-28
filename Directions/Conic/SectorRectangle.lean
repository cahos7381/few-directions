module

public import Directions.Conic.SectorShifts

/-!
# Counting clean crossings and extracting a complete rectangle
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

variable {α β : Type*} {A : Finset α} {B : Finset β} {r : ℕ}
variable {P U V : Finset ℂ} {x y z : ℂ} {i j : ℕ}

theorem pair_count (hp : Regular P) :
    2 * (pairs P).card = P.card * P.card - P.card := by
  let T := P.offDiag.filter fun a => a.1.re < a.2.re
  let U := P.offDiag.filter fun a => ¬ a.1.re < a.2.re
  have he : pairs P = T := by
    ext a
    simp only [pairs,T,mem_filter,mem_product,mem_offDiag]
    exact ⟨fun h => ⟨⟨h.1.1,h.1.2,fun e => h.2.ne (congrArg Complex.re e)⟩,h.2⟩,
      fun h => ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩⟩
  have hu : U = T.image Prod.swap := by
    ext a
    constructor
    · intro h
      obtain ⟨ha,hb⟩ := mem_filter.mp h
      obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp ha
      exact mem_image.mpr ⟨a.swap,mem_filter.mpr
        ⟨mem_offDiag.mpr ⟨h₂,h₁,hne.symm⟩,
          (le_of_not_gt hb).lt_of_ne (hp.re_ne h₂ h₁ hne.symm)⟩,rfl⟩
    intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨h,h'⟩ := mem_filter.mp ha
    obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp h
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨h₂,h₁,hne.symm⟩,h'.not_gt⟩
  have hsum : T.card + U.card = P.offDiag.card := card_filter_add_card_filter_not _
  rw [hu,card_image_of_injective _ Prod.swap_injective,offDiag_card] at hsum
  rw [he]
  omega

theorem active_sum (hp : Regular P) {L B : ℕ} (hL : 0 < L)
    (hm : (slopeSet P).card ≤ B * L) :
    (∑ b ∈ range B, (active P (b*L) ((b+1)*L)).card) = (pairs P).card := by
  let t (a : ℂ × ℂ) := tick P a.1 a.2 / L
  have h (b : ℕ) : active P (b*L) ((b+1)*L) =
      (pairs P).filter fun a => t a = b := by
    ext a
    simp only [active,mem_filter,t,Nat.div_eq_iff hL,Nat.add_mul,one_mul]
    exact and_congr_right fun _ => and_congr_right fun _ => by omega
  simp_rw [h]
  rw [sum_card_fiberwise_eq_card_filter]
  apply congrArg Finset.card
  apply filter_eq_self.mpr
  intro a ha
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  obtain ⟨hx,hy⟩ := mem_product.mp h₁
  exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hL).mpr
    ((hp.tick_lt hx hy (fun e => h₂.ne (congrArg Complex.re e))).trans_le hm))

theorem clean_sum (hp : Regular P) {L B : ℕ} (hL : 0 < L)
    (hm : (slopeSet P).card ≤ B * L) :
    (pairs P).card ≤ (∑ b ∈ range B, (clean P (b*L) ((b+1)*L)).card) +
      (turns P).card * L := by
  have h : ∀ b, (active P (b*L) ((b+1)*L)).card ≤
      (clean P (b*L) ((b+1)*L)).card + (mixed P (b*L) ((b+1)*L)).card * L := by
    intro b
    have he : (b+1)*L - b*L = L := by rw [Nat.add_mul,one_mul];omega
    simpa only [he] using clean_loss hp (b*L) ((b+1)*L)
  have hs := sum_le_sum (s := range B) (fun b _ => h b)
  rw [active_sum hp hL hm,sum_add_distrib,← sum_mul] at hs
  exact hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right L (mixed_sum hp L B)) _)

theorem turn_rectangle (hp : Regular P) {L B : ℕ} (hL : 0 < L)
    (hm : (slopeSet P).card ≤ B * L) (hr : 0 < r)
    (hk : 2*(B*((P.card+P.card)*(r-1))+(turns P).card*L) <
      P.card*P.card - P.card) :
    ∃ b < B, ∃ X ⊆ P, ∃ Y ⊆ P, r ≤ X.card ∧ r ≤ Y.card ∧
      still P X (b*L) ((b+1)*L) ∧ still P Y (b*L) ((b+1)*L) ∧
      (∀ x ∈ X, ∀ y ∈ Y, meeting P (b*L) ((b+1)*L) x y) ∧
      segment P (teamR P (b*L) ((b+1)*L)) X (b*L) ∧
      segment P (teamL P (b*L) ((b+1)*L)) Y (b*L) := by
  have hs : (∑ _ ∈ range B, ((P.card+P.card)*(r-1))) <
      ∑ b ∈ range B, (clean P (b*L) ((b+1)*L)).card := by
    rw [sum_const_nat (m := (P.card+P.card)*(r-1)) (fun _ _ => rfl),card_range]
    have hc := clean_sum hp hL hm
    rw [← pair_count hp] at hk
    omega
  obtain ⟨b,hb,hb'⟩ := exists_lt_of_sum_lt hs
  let i := b*L
  let j := (b+1)*L
  let U := teamR P i j
  let V := teamL P i j
  have hu : U ⊆ P := filter_subset _ _
  have hv : V ⊆ P := filter_subset _ _
  have hd : (U.card+V.card)*(r-1) < (clean P i j).card :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add (card_le_card hu) (card_le_card hv))) hb'
  rw [clean_card] at hd
  have hij : i ≤ j := Nat.mul_le_mul_right _ (Nat.le_succ b)
  obtain ⟨X,hX,Y,hY,hx,hy,hxy,sx,sy⟩ := meeting_rectangle hp hu hv hij
    (teamR_still hp i j) (teamL_still hp i j) hr hd
  exact ⟨b,mem_range.mp hb,X,hX.trans hu,Y,hY.trans hv,hx,hy,
    fun _ ha _ hb => teamR_still hp i j _ (hX ha) _ (hX hb),
    fun _ ha _ hb => teamL_still hp i j _ (hY ha) _ (hY hb),hxy,sx,sy⟩

end Directions.Wiring.Sectors
