module

public import Addenda.Asymptotics.Power28Shells

/-!
# Two-observer bound on a family with few direction windows
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

variable {P W T : Finset ℂ} {E : Finset (ℂ × ℂ)} {B q t u r s : ℝ}
  {J U b : ℕ} {x y p : ℂ}

def common (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (x y : ℂ) :=
  P.filter fun p => (p,x) ∈ E ∧ (p,y) ∈ E

theorem fork_sum (he : E ⊆ P ×ˢ P) :
    E.card^2 ≤ P.card*∑ x ∈ P, ∑ y ∈ P, (common P E x y).card := by
  let f := fun p x => if (p,x) ∈ E then 1 else (0 : ℕ)
  have ha : E.card = ∑ p ∈ P, ∑ x ∈ P, f p x := by
    have hh : (P ×ˢ P).filter (· ∈ E) = E := by
      ext e
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨he h,h⟩⟩
    rw [← congrArg Finset.card hh,card_filter,sum_product]
  have hb (x y) : (common P E x y).card = ∑ p ∈ P, f p x*f p y := by
    rw [common,card_filter]
    apply sum_congr rfl
    intro p _
    by_cases h : (p,x) ∈ E <;> simp [f,h]
  have hh := sum_mul_sq_le_sq_mul_sq P (fun _ => 1) (fun p => ∑ x ∈ P, f p x)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at hh
  rw [ha]
  apply hh.trans
  apply Nat.mul_le_mul_left
  simp_rw [sq,sum_mul,mul_sum,hb]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [sum_comm]

theorem fork_estimate (he : E ⊆ P ×ˢ P) (hu : Sparse P s U)
    (hc : ∀ x ∈ P, ∀ y ∈ P, s < dist x y → (common P E x y).card ≤ U+J) :
    E.card^2 ≤ P.card^3*(2*U+J) := by
  have hb (x) (hx : x ∈ P) :
      ∑ y ∈ P, (common P E x y).card ≤ P.card*(2*U+J) := by
    have hh (y) (hy : y ∈ P) :
        (common P E x y).card ≤ (if dist x y ≤ s then P.card else 0) + (U+J) := by
      split
      · exact (card_le_card (filter_subset _ _)).trans (Nat.le_add_right _ _)
      · simpa only [zero_add] using hc _ hx _ hy (lt_of_not_ge (by assumption))
    apply (sum_le_sum hh).trans
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
    have hx' : (P.filter fun y => dist x y ≤ s).card ≤ U := hu.ball hx
    linarith only [Nat.mul_le_mul_right P.card hx']
  apply (fork_sum he).trans
  have hh := sum_le_sum hb
  rw [sum_const,smul_eq_mul] at hh
  exact (Nat.mul_le_mul_left _ hh).trans_eq (by ring)

theorem front_witness (he : (p,x) ∈ front P T W q t) :
    p ∈ W ∧ ∃ d ∈ T, dist d (fan x p) ≤ t := by
  obtain ⟨hm,he⟩ := mem_inter.mp he
  obtain ⟨d,hd,hp⟩ := mem_biUnion.mp he
  exact ⟨(mem_product.mp hm).1,d,hd,(mem_node.mp (mem_edges.mp hp).2).2⟩

theorem double_eyes (h : Strips P B q t) (hW : Local P W u r J)
    (hu : Sparse P s U) (hs : 0 < s) (hs' : s ≤ 1)
    (hg : 32*t*B^3 ≤ u*s^4)
    (hx : x ∈ P) (hy : y ∈ P) (hxy : s < dist x y) :
    (common P (front P T W q t) x y).card ≤ U+T.card^2*J := by
  let F := common P (front P T W q t) x y
  let S := farSide P s x y
  let V := fun e : ℂ × ℂ =>
    (F ∩ S).filter fun p => dist e.1 (fan x p) ≤ t ∧ dist e.2 (fan y p) ≤ t
  have hne := dist_pos.mp (hs.trans hxy)
  have hp := h.size.start
  have hB := h.positive
  have hnu : 0 < u := pos_of_mul_pos_left ((show 0 < 32*t*B^3 by positivity).trans_le hg)
    (by positivity)
  have ht : 32*t*B^3 ≤ u*‖y-x‖*s^3 := by
    rw [dist_comm,dist_eq_norm] at hxy
    linarith only [hg,mul_le_mul_of_nonneg_left hxy.le (show 0 ≤ u*s^3 by positivity)]
  have hv (e : ℂ × ℂ) (_ : e ∈ T ×ˢ T) : (V e).card ≤ J := by
    rcases (V e).eq_empty_or_nonempty with he|⟨p,he⟩
    · simp [he]
    obtain ⟨he,h₁,h₂⟩ := mem_filter.mp he
    obtain ⟨hF,hS⟩ := mem_inter.mp he
    have hpW := (front_witness (mem_filter.mp hF).2.1).1
    apply le_trans _ (hW.weak _ hpW)
    apply card_le_card
    intro z hz
    obtain ⟨hz,h₃,h₄⟩ := mem_filter.mp hz
    obtain ⟨hzF,hzS⟩ := mem_inter.mp hz
    have h8 : 2*t ≤ 8*t/s := by
      rw [le_div_iff₀ hs]
      nlinarith
    refine mem_node.mpr ⟨(mem_filter.mp hzF).1,?_⟩
    rw [dist_comm,dist_eq_norm]
    refine (localize h.diam hx hy hne hS hzS hs hp ht ?_ ?_).trans (by nlinarith)
    · exact (dist_triangle_left _ _ e.1).trans (by linarith)
    · exact (dist_triangle_left _ _ e.2).trans (by linarith)
  have hsub : F ⊆ (P \ S) ∪ (T ×ˢ T).biUnion V := by
    intro p hp
    by_cases hh : p ∈ S
    · obtain ⟨hp₁,hp₂⟩ := (mem_filter.mp hp).2
      obtain ⟨_,d,hd,hd'⟩ := front_witness hp₁
      obtain ⟨_,e,he,he'⟩ := front_witness hp₂
      exact mem_union_right _ (mem_biUnion.mpr ⟨(d,e),mem_product.mpr ⟨hd,he⟩,
        mem_filter.mpr ⟨mem_inter.mpr ⟨hp,hh⟩,hd',he'⟩⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp hp).1,hh⟩)
  apply ((card_le_card hsub).trans (card_union_le ..)).trans
  apply Nat.add_le_add
  · apply le_trans _ (hu _ (direction_unit hne) _ hx)
    apply card_le_card
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    exact mem_filter.mpr ⟨hp,le_of_not_gt fun h => hn (mem_filter.mpr ⟨hp,h⟩)⟩
  · have hm := sum_le_card_nsmul _ _ _ hv
    rw [card_product,smul_eq_mul,← sq] at hm
    exact card_biUnion_le.trans hm

end Directions.BandGap.Escape28.Power28

