module

public import Addenda.Asymptotics.Power28Family

/-!
# Close pairs in one parallel strip and their total multiplicity
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

variable {P T W X : Finset ℂ} {Z : ℂ → ℂ} {B q t u r s : ℝ} {J i j l : ℕ} {k : ℤ}

def annulus (W : Finset ℂ) (u s : ℝ) :=
  (W ×ˢ W).filter fun e => u < dist e.1 e.2 ∧ dist e.1 e.2 ≤ s

def inside (W X : Finset ℂ) (u s : ℝ) :=
  (annulus W u s).filter fun e => e.1 ∈ X ∧ e.2 ∈ X

theorem reps_with_cost (hW : W ⊆ P) (hweak : ∀ x ∈ W, (node P u x).card ≤ J)
    (X : Finset ℂ) (hs : 0 < s) :
    ∃ F, Representatives ∅ X F s J ∧
      (W ∩ X).card ≤ J*F.card + (inside W X u s).card := by
  obtain ⟨F,hF,hfar,hcover⟩ := net (W ∩ X) (by positivity : 0 ≤ s/2)
  have hsub : W ∩ X ⊆ F.biUnion (node P u) ∪ (inside W X u s).image Prod.snd := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hcover _ hx
    obtain ⟨hxW,hxX⟩ := mem_inter.mp hx
    obtain ⟨hyW,hyX⟩ := mem_inter.mp (hF hy)
    rcases le_or_gt (dist y x) u with hd|hd
    · exact mem_union_left _ (mem_biUnion.mpr ⟨y,hy,mem_node.mpr ⟨hW hxW,hd⟩⟩)
    · apply mem_union_right
      refine mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨hyW,hxW⟩,hd,?_⟩,hyX,hxX⟩,rfl⟩
      change dist y x ≤ s
      linarith
  refine ⟨F,⟨hF.trans inter_subset_right,?_,by simp⟩,?_⟩
  · intro x hx y hy hne
    have hd : 2*(s/2) < dist x y := hfar hx hy hne
    rw [dist_comm,dist_eq_norm] at hd
    linarith
  · apply ((card_le_card hsub).trans (card_union_le ..)).trans
    refine Nat.add_le_add (card_biUnion_le.trans ?_) card_image_le
    rw [mul_comm,← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun _ hx => hweak _ (mem_inter.mp (hF hx)).1

theorem inside_split (W X : Finset ℂ) (u r s : ℝ) :
    (inside W X u s).card ≤ (inside W X u r).card + (inside W X r s).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro e he
  obtain ⟨he,hm⟩ := mem_filter.mp he
  obtain ⟨he,hu,hs⟩ := mem_filter.mp he
  rcases le_or_gt (dist e.1 e.2) r with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨he,hu,h⟩,hm⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨he,h,hs⟩,hm⟩)

theorem slab_direction {x y z : ℂ} {m : ℤ}
    (h : Strips P B s t) (hz : ‖z‖ = 1)
    (hx : x ∈ slab P z B t m) (hy : y ∈ slab P z B t m)
    (hfar : s < dist x y) :
    dist (code z) (code (x-y)) ≤ t/s^2 := by
  have hp := h.size.pos
  have ht := h.size.start
  rw [dist_eq_norm] at hfar
  have hv := hp.trans hfar
  rw [det_code hz (norm_pos_iff.mp hv),div_le_iff₀ hv,det_diff]
  linarith [slab_width h hx hy,h.narrow,
    mul_le_mul_of_nonneg_left hfar.le (by positivity : 0 ≤ t/s^2),
    show 0 ≤ t*B from mul_nonneg ht.le h.positive.le]

def containing (Y : Finset (ℂ × ℤ)) (X : ℂ × ℤ → Finset ℂ) (e : ℂ × ℂ) :=
  Y.filter fun v => e.1 ∈ X v ∧ e.2 ∈ X v

theorem Roll.overlap (h : Roll P T Z B q t r i) (hj : j ≤ i) (hjq : r^(j+1) ≤ q)
    (hs : Scale P T q t (2^l)) (k : ℤ) (e : ℂ × ℂ)
    (hfar : r^(j+1) < dist e.1 e.2) :
    (containing (cells P T Z B q t k) (cell P Z B t) e).card ≤ 1024*2^(j+1) := by
  have hm := h.grad.around h.sep hj (h.bounds j hjq).2.1
    (show 0 < (2^l)^10 by positivity) (L := 1024) hs (code (e.1-e.2))
  refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) hm
  · rintro ⟨d,m⟩ hv
    obtain ⟨hv,hx,hy⟩ := mem_filter.mp hv
    have hd := (cells_iff.mp hv).1
    obtain ⟨hz,hcode⟩ := h.rays d hd
    refine mem_node.mpr ⟨hd,?_⟩
    have hh := slab_direction (h.fine j hj) hz (m := m) hx hy hfar
    rw [hcode,dist_comm] at hh
    exact hh
  · rintro ⟨d,m⟩ hm ⟨d',m'⟩ hm' hEq
    change d=d' at hEq
    subst d'
    obtain ⟨hm,hx,_⟩ := mem_filter.mp hm
    obtain ⟨hm',hy,_⟩ := mem_filter.mp hm'
    have hpar := ((layer_iff.mp (cells_iff.mp hm).2).1.trans
      (layer_iff.mp (cells_iff.mp hm').2).1.symm)
    refine Prod.ext rfl ?_
    by_contra he
    exact disjoint_left.mp (slab_disjoint h.strips (Z d) hpar he) hx hy

theorem Roll.shell (h : Roll P T Z B q t r i) (hj : j ≤ i) (hjq : r^(j+1) ≤ q)
    (hs : Scale P T q t (2^l)) (W : Finset ℂ) (k : ℤ) (s : ℝ) :
    (∑ v ∈ cells P T Z B q t k, (inside W (cell P Z B t v) (r^(j+1)) s).card) ≤
      (annulus W (r^(j+1)) s).card*(1024*2^(j+1)) := by
  have he : (∑ v ∈ cells P T Z B q t k,
      (inside W (cell P Z B t v) (r^(j+1)) s).card) =
      ∑ e ∈ annulus W (r^(j+1)) s,
        (containing (cells P T Z B q t k) (cell P Z B t) e).card := by
    simp_rw [inside,containing,card_filter]
    rw [sum_comm]
  rw [he,← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun e he => h.overlap hj hjq hs k e (mem_filter.mp he).2.1

end Directions.BandGap.Escape28.Power28

