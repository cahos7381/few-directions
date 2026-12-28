module

public import Directions.Margin.Sift27Cells

/-!
# Strip bounds for all cells and the isotropic energy input
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R B : ℝ} {t : ℂ → ℝ} {d e b : ℂ}

theorem form_mono {E F : Finset (ℂ × ℂ)} (h : E ⊆ F) (z : ℂ → ℝ) :
    form E z ≤ form F z := sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

theorem Packing.strip (h : Packing (codes P) T a q t) (hd : d ∈ T)
    (hg : General P) (ha : 2 ≤ a) (hR : 0 < R) (hq : 0 < q)
    (hdiam : ∀ p ∈ P, ∀ y ∈ P, ‖p-y‖ ≤ B)
    (hw : 4 * a * a * (q * B) ≤ R) (z : ℂ → ℝ) :
    (1 - (a:ℝ)⁻¹) * form (edges P (innerBall (codes P) t d) (R/2)) z ≤
      2 * budget P (t d/q) a d * mass P z := by
  have hp : 0 < a := by omega
  have ht := h.pos d hd
  let g := R / (2 * a)
  have hgap : 0 < g := by unfold g; positivity
  have he : (a:ℝ) * g = R/2 := by unfold g; field_simp
  have hwidth : 2 * a * (t d * B) ≤ t d / q * g := by
    have h₁ : 2 * a * (t d * B) = t d / q * (4 * a * a * (q * B) / (2 * a)) := by
      field_simp
      ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw (by positivity))
      (by positivity)
  have hsep : Apart {d} (t d) := by
    intro x hx y hy hne
    exact (hne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
  have hsub : edges P (innerBall (codes P) t d) (R/2) ⊆
      edges P (part (codes P) {d} (t d) d) (R/2) := by
    intro e he
    exact mem_edges.mpr ⟨(mem_edges.mp he).1,
      node_part hsep (mem_singleton_self d) (mem_edges.mp he).2⟩
  have ht' := part_bound hg (h.sub hd) ha ht.le (by positivity : 0 < t d/q)
    hgap hdiam hwidth {d} z
  rw [he] at ht'
  exact le_trans (mul_le_mul_of_nonneg_left (form_mono hsub z)
    (by linarith [(inverse_bounds ha).2])) ht'

def full (P T : Finset ℂ) (t : ℂ → ℝ) (R : ℝ) (d : ℂ) :=
  edges P (cell (codes P) T t d) (R/2)

theorem Packing.system (h : Packing (codes P) T a q t)
    (hg : General P) (ha : 2 ≤ a) (hR : 0 < R) (hq : 0 < q)
    (hdiam : ∀ p ∈ P, ∀ y ∈ P, ‖p-y‖ ≤ B)
    (hw : 4 * a * a * (q * B) ≤ R) :
    System P (roster (codes P) T t) (full P T t R)
      (fee P T q t a) (R/2) (2*q) (a:ℝ)⁻¹ := by
  refine ⟨roster_subset h.sub t,?_,?_,?_,?_,?_⟩
  · intro x hx y hy hne
    apply disjoint_left.mpr
    intro e he he'
    exact disjoint_left.mp (h.cells_disjoint hx hy hne)
      (mem_edges.mp he).2 (mem_edges.mp he').2
  · ext e
    constructor
    · intro he
      obtain ⟨d,_,hd⟩ := mem_biUnion.mp he
      exact (mem_edges.mp hd).1
    · intro he
      obtain ⟨⟨hp,hy,hne⟩,_⟩ := mem_long.mp he
      obtain ⟨d,hd,hmem⟩ := roster_cover h.center (code_sub_mem hp hy hne)
      exact mem_biUnion.mpr ⟨d,hd,mem_edges.mpr ⟨he,hmem⟩⟩
  · intro d _ e he
    have hm := (mem_edges.mp he).2
    by_cases hd : d ∈ T
    · rw [cell,ite_eq_left hd] at hm
      exact (mem_node.mp hm).2.trans (by linarith [h.small d hd])
    · rw [cell,ite_eq_right hd,mem_singleton] at hm
      rw [hm,dist_self]
      positivity
  · intro d _
    unfold fee
    split
    · exact budget_nonneg P _ ha d
    · norm_num
  · intro d _ z
    unfold fee full cell
    by_cases hd : d ∈ T
    · rw [ite_eq_left hd,ite_eq_left hd]
      exact h.strip hd hg ha hR hq hdiam hw z
    · rw [ite_eq_right hd,ite_eq_right hd]
      exact single_bound hg ha d (R/2) z

end Directions.BandGap.Sift
