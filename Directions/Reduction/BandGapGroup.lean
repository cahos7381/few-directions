module

public import Directions.Reduction.BandGapLocal
public import Directions.Reduction.BandGapSlide

/-!
# Every group obeys a strip capacity bound for its full quadratic form
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P S D W : Finset ℂ} {x y u v z : ℂ} {r s g w : ℝ} {a : ℕ}


variable {d : ℂ} {A T : Finset ℂ} {B t : ℝ} {e : ℂ × ℂ}

def long (P : Finset ℂ) (t : ℝ) :=
  P.offDiag.filter fun e => t < ‖e.1 - e.2‖

def edges (P A : Finset ℂ) (t : ℝ) :=
  (long P t).filter fun e => code (e.1 - e.2) ∈ A

@[simp]
theorem mem_long :
    e ∈ long P t ↔ (e.1 ∈ P ∧ e.2 ∈ P ∧ e.1 ≠ e.2) ∧ t < ‖e.1 - e.2‖ := by
  simp only [long,mem_filter,mem_offDiag]

@[simp]
theorem mem_edges :
    e ∈ edges P A t ↔ e ∈ long P t ∧ code (e.1 - e.2) ∈ A := mem_filter

theorem edges_subset (P A : Finset ℂ) (t : ℝ) : edges P A t ⊆ P ×ˢ P := by
  intro e he
  obtain ⟨⟨hx,hy,_⟩,_⟩ := mem_long.mp (mem_edges.mp he).1
  exact mem_product.mpr ⟨hx,hy⟩

theorem budget_nonneg (P : Finset ℂ) (s : ℝ) (ha : 2 ≤ a) (d : ℂ) :
    0 ≤ budget P s a d := by
  have hi := (inverse_bounds ha).2
  exact div_nonneg (by positivity) (by linarith)

theorem part_bound (hg : General P) (hd : d ∈ codes P)
    (ha : 2 ≤ a) (hr : 0 ≤ r) (hs : 0 < s) (hgap : 0 < g)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, ‖p-q‖ ≤ B)
    (hw : 2 * a * (r * B) ≤ s * g) (T : Finset ℂ) (z : ℂ → ℝ) :
    (1 - (a:ℝ)⁻¹) * form (edges P (part (codes P) T r d) (a*g)) z ≤
      2 * budget P s a d * mass P z := by
  obtain ⟨u,hu,rfl⟩ := unit_of_code hd
  have ha' : 0 < a := by omega
  have hp : (0:ℝ) < a := by positivity
  let t := s*g/(2*a)
  have ht : 0 < t := by unfold t; positivity
  have hw' : r*B ≤ t := by
    unfold t
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*a)]
    linarith
  have hl : (a:ℝ)*t = s*g/2 := by
    unfold t
    field_simp
  refine slide ha' ht (budget_nonneg P s ha (code u)) (edges_subset ..) (det u) ?_ ?_ z
  · intro e he
    obtain ⟨hm,hc⟩ := mem_edges.mp he
    obtain ⟨⟨hx,hy,hxy⟩,_⟩ := mem_long.mp hm
    have hd := (mem_part.mp hc).2.2
    exact (height_of_label hu hxy hd).trans
      ((mul_le_mul_of_nonneg_left (hdiam _ hx _ hy) hr).trans hw')
  · intro A hA hthin hedge
    obtain ⟨e,he,hx,hy⟩ := hedge
    rw [hl] at hthin
    exact capacity_of_strip hg ha hs.le hgap (code u) u hu rfl A hA hthin
      ⟨e.2,hy,e.1,hx,(mem_long.mp (mem_edges.mp he).1).2⟩

end BandGap

end Directions
