module

public import Directions.Classification.Escape28Triangle
public import Directions.Classification.Escape28Strong

/-!
# Two crowded disks force a small code for the remaining points
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28

variable {P S : Finset ℂ} {x y z u v w p : ℂ} {B q r δ : ℝ} {a Q : ℕ}

def loaded (P : Finset ℂ) (r : ℝ) (Q : ℕ) :=
  P.filter fun x => P.card ≤ Q*(node P r x).card

theorem crowd (hg : General P) (hp : p ∈ P)
    (hq : 0 < q) (hr : 0 < r) (hs : r ≤ q) (hf : q < ‖p-x‖) :
    (node P r x).card ≤ (node (codes P) (2*r/q) (fan x p)).card := by
  have ht : node P r x ⊆ P := filter_subset _ _
  have hn : p ∉ node P r x := by
    intro hh
    have hd := (mem_node.mp hh).2
    rw [dist_comm,dist_eq_norm] at hd
    exact hf.not_ge (hd.trans hs)
  apply card_le_card_of_injOn (fan p) _ (hg.fan_injective hp ht hn)
  intro z hz
  have hne : z ≠ p := fun he => hn (he ▸ hz)
  have hi : x ≠ p := (sub_ne_zero.mp (norm_pos_iff.mp (hq.trans hf))).symm
  refine mem_node.mpr ⟨code_sub_mem (ht hz) hp hne,?_⟩
  rw [fan,fan,code_sub_swap p x,dist_comm]
  apply label_of_short_move hne hi
  have hh := (mem_node.mp hz).2
  rw [dist_eq_norm] at hh
  rw [norm_sub_rev x p,div_mul_eq_mul_div,le_div_iff₀ hq]
  linarith [mul_le_mul_of_nonneg_right hh hq.le,mul_le_mul_of_nonneg_left hf.le hr.le]

theorem observe (hs : Slack P B a q) (hx : x ∈ loaded P r Q)
    (hq : 0 < q) (hr : 0 < r) (hrq : r ≤ q)
    (hS : S ⊆ P) (hf : ∀ p ∈ S, q < ‖p-x‖) :
    ∃ f : ℂ → ℂ, (S.image f).card ≤ 2*Q ∧
      ∀ p ∈ S, ∀ z ∈ S, f p = f z → dist (fan x p) (fan x z) ≤ 8*r/q := by
  obtain ⟨_,hload⟩ := mem_filter.mp hx
  obtain ⟨T,hT,hsep,hcov⟩ := net (S.image (fan x)) (by positivity : 0 ≤ 2*r/q)
  have ht : T.card ≤ 2*Q := by
    have hh : ∀ d ∈ T, P.card ≤ Q*(node (codes P) (2*r/q) d).card := by
      intro d hd
      obtain ⟨p,hp,rfl⟩ := mem_image.mp (hT hd)
      exact hload.trans (Nat.mul_le_mul_left Q
        (crowd hs.general (hS hp) hq hr hrq (hf _ hp)))
    have hu := sum_le_sum hh
    rw [sum_const,smul_eq_mul,← mul_sum] at hu
    apply Nat.le_of_mul_le_mul_right _ hs.size
    exact hu.trans ((Nat.mul_le_mul_left Q
      ((cap_sum (codes P) hsep le_rfl).trans hs.cap)).trans_eq (by ring))
  choose! f hw using fun p hp => hcov (fan x p) (mem_image_of_mem (fan x) (show p ∈ S from hp))
  refine ⟨f,(card_le_card (image_subset_iff.mpr (fun _ hp => (hw _ hp).1))).trans ht,?_⟩
  intro p hp z hz he
  have h₁ := (hw p hp).2
  have h₂ := (hw z hz).2
  rw [← he] at h₂
  rw [dist_comm] at h₁
  exact (dist_triangle _ (f p) _).trans
    (by linarith [show 8*r/q = 2*(2*r/q)+2*(2*r/q) by ring])

theorem locator (hs : Slack P B a q) (hx : x ∈ loaded P r Q) (hy : y ∈ loaded P r Q)
    (he : x ≠ y) (hq : 0 < q) (hr : 0 < r) (hrq : r ≤ q)
    (hfar : 32*r*B^3 ≤ δ*‖y-x‖*q^3) :
    ∃ f : ℂ → ℂ × ℂ, ((farSide P q x y).image f).card ≤ (2*Q)^2 ∧
      ∀ p ∈ farSide P q x y, ∀ z ∈ farSide P q x y, f p = f z → ‖z-p‖ ≤ δ*q/4 := by
  let S := farSide P q x y
  have hS : S ⊆ P := filter_subset _ _
  obtain ⟨f,hf,h₁⟩ := observe hs hx hq hr hrq hS (fun _ hp => (remote_both he hp).1)
  obtain ⟨g,hg,h₂⟩ := observe hs hy hq hr hrq hS (fun _ hp => (remote_both he hp).2)
  refine ⟨fun p => (f p,g p),?_,?_⟩
  · have hh : S.image (fun p => (f p,g p)) ⊆ S.image f ×ˢ S.image g :=
      image_subset_iff.mpr (fun p hp =>
        mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩)
    exact (card_le_card hh).trans (by rw [card_product,sq]; exact Nat.mul_le_mul hf hg)
  intro p hp z hz hh
  obtain ⟨ha,hb⟩ := Prod.mk.inj hh
  exact localize hs.diam (mem_filter.mp hx).1 (mem_filter.mp hy).1 he hp hz hq hr hfar
    (h₁ _ hp _ hz ha) (h₂ _ hp _ hz hb)

end Directions.BandGap.Escape28
