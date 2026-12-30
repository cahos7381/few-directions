module

public import Addenda.Asymptotics.Power28Sight

/-!
# Intersections of rich strips in distinct direction windows
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

variable {P G S : Finset ℂ} {B δ α : ℝ} {b Q : ℕ} {x y z w : ℂ}

def dense (P G : Finset ℂ) (z : ℂ) (δ : ℝ) (Q : ℕ) :=
  G ∩ loadedStripe P z δ Q

def crossing (P G : Finset ℂ) (z w : ℂ) (δ : ℝ) (e : ℂ × ℂ) :=
  G.filter fun p => e.1 ∈ stripe P z δ p ∧ e.2 ∈ stripe P w δ p

theorem cross_width {p : ℂ} (hx : p ∈ stripe P z δ x) (hy : p ∈ stripe P z δ y) :
    |det z (y-x)| ≤ 2*δ := by
  rw [det_diff,abs_le]
  have h₁ := abs_le.mp (mem_filter.mp hx).2
  have h₂ := abs_le.mp (mem_filter.mp hy).2
  constructor <;> linarith

theorem cross_dist {e : ℂ × ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hδ : 0 < δ)
    (hd : δ < dist (code z) (code w)) (hx : x ∈ crossing P G z w (δ^2*B) e)
    (hy : y ∈ crossing P G z w (δ^2*B) e) :
    dist x y ≤ 8*δ*B := by
  obtain ⟨_,hx₁,hx₂⟩ := mem_filter.mp hx
  obtain ⟨_,hy₁,hy₂⟩ := mem_filter.mp hy
  have hn := angle_formula (norm_pos_iff.mp (show 0 < ‖z‖ by rw [hz]; norm_num))
    (norm_pos_iff.mp (show 0 < ‖w‖ by rw [hw]; norm_num))
  rw [hz,hw,mul_one,mul_one] at hn
  have hh := triangulate z w (y-x)
  rw [hw,hz,mul_one,mul_one] at hh
  rw [dist_comm,dist_eq_norm]
  apply le_of_mul_le_mul_left _ hδ
  linarith only [mul_le_mul_of_nonneg_right (hd.le.trans hn.ge) (norm_nonneg (y-x)),hh,
    cross_width hx₁ hy₁,cross_width hx₂ hy₂]

def CleanAt (P G : Finset ℂ) (α r : ℝ) : Prop :=
  ∀ x ∈ G, ((others P r x).card : ℝ) ≤ 4*P.card*r^α

theorem cross_count (hg : CleanAt P G α (8*δ*B)) (gs : G ⊆ P)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hδ : 0 < δ) (_hB : 0 < B)
    (hd : δ < dist (code z) (code w)) (hn : Q^8 ≤ P.card)
    (ht : (Q:ℝ)^8*(8*δ*B)^α ≤ 1) (e : ℂ × ℂ) :
    Q^8*(crossing P G z w (δ^2*B) e).card ≤ 5*P.card := by
  let S := crossing P G z w (δ^2*B) e
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · change Q^8*S.card ≤ _
    simp [h]
  have hs : S.erase x ⊆ others P (8*δ*B) x := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    exact mem_erase.mpr ⟨hne,mem_node.mpr
      ⟨gs (mem_filter.mp hy).1,cross_dist hz hw hδ hd hx hy⟩⟩
  have hh := hg x (mem_filter.mp hx).1
  have hc := (Nat.cast_le (α := ℝ)).mpr (card_le_card hs)
  have h₁ : (Q:ℝ)^8*((S.erase x).card:ℝ) ≤ 4*P.card := by
    linarith only [mul_le_mul_of_nonneg_left (hc.trans hh) (show 0 ≤ (Q:ℝ)^8 by positivity),
      mul_le_mul_of_nonneg_right ht (show 0 ≤ (P.card:ℝ) by positivity)]
  have h₂ : Q^8*(S.erase x).card ≤ 4*P.card := by exact_mod_cast h₁
  change Q^8*S.card ≤ _
  rw [← card_erase_add_one hx]
  linarith only [hn,h₂]

theorem count_intersections (P S : Finset ℂ) (z w : ℂ) (δ : ℝ) :
    ∑ x ∈ S, (stripe P z δ x).card*(stripe P w δ x).card =
      ∑ e ∈ P ×ˢ P, (crossing P S z w δ e).card := by
  have he (x : ℂ) : stripe P z δ x ×ˢ stripe P w δ x =
      (P ×ˢ P).filter fun e => e.1 ∈ stripe P z δ x ∧ e.2 ∈ stripe P w δ x := by
    ext e
    simp only [stripe,mem_product,mem_filter]
    tauto
  simp_rw [← card_product,he,crossing,card_filter]
  rw [sum_comm]

theorem dense_intersection (hg : CleanAt P G α (8*δ*B)) (gs : G ⊆ P)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hδ : 0 < δ) (hB : 0 < B)
    (hd : δ < dist (code z) (code w)) (hp : 0 < P.card)
    (hn : Q^8 ≤ P.card) (ht : (Q:ℝ)^8*(8*δ*B)^α ≤ 1) (hb : 8*b ≤ Q) (hq : 0 < Q) :
    64*b^2*(dense P G z (δ^2*B) (2*b*Q) ∩ dense P G w (δ^2*B) (2*b*Q)).card ≤
      P.card := by
  let S := dense P G z (δ^2*B) (2*b*Q) ∩ dense P G w (δ^2*B) (2*b*Q)
  have hS : S ⊆ G := inter_subset_left.trans inter_subset_left
  have hl (x) (hx : x ∈ S) :
      P.card^2 ≤ (2*b*Q)^2*((stripe P z (δ^2*B) x).card*(stripe P w (δ^2*B) x).card) := by
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    have h₁ := (mem_filter.mp (mem_inter.mp hx).2).2
    have h₂ := (mem_filter.mp (mem_inter.mp hy).2).2
    rw [sq]
    exact (Nat.mul_le_mul h₁ h₂).trans_eq (by ring)
  have hh := sum_le_sum hl
  rw [sum_const,smul_eq_mul,← mul_sum,count_intersections] at hh
  have he (e) (_ : e ∈ P ×ˢ P) :
      Q^8*(crossing P S z w (δ^2*B) e).card ≤ 5*P.card :=
    (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ hS))).trans
      (cross_count hg gs hz hw hδ hB hd hn ht e)
  have hu := sum_le_sum he
  rw [← mul_sum,sum_const,card_product,smul_eq_mul] at hu
  have hc : Q^8*S.card ≤ 5*(2*b*Q)^2*P.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < P.card^2 by positivity)
    linarith only [Nat.mul_le_mul_left (Q^8) hh,Nat.mul_le_mul_left ((2*b*Q)^2) hu]
  have hcost : 64*b^2*(5*(2*b*Q)^2) ≤ Q^8 := by
    have h₁ := Nat.mul_le_mul_right (Q^2) (Nat.pow_le_pow_left hb 4)
    have h₂ := Nat.pow_le_pow_right hq (show 6 ≤ 8 by decide)
    linarith only [h₁,h₂,Nat.zero_le (b^4*Q^2)]
  change 64*b^2*S.card ≤ _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Q^8 by positivity)
  linarith only [Nat.mul_le_mul_left (64*b^2) hc,Nat.mul_le_mul_right P.card hcost]

end Directions.BandGap.Escape28.Power28

