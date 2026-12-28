module

public import Directions.Margin.Sift27Cover

/-!
# Neighbor rows and the two scale regimes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R B : ℝ} {t : ℂ → ℝ} {d e b : ℂ}
variable {s : ℂ → ℂ} {r : ℂ → ℝ} {Y : ℂ → Finset ℂ} {x y z : ℂ}

/-- Scale inequalities used in the geometric estimates. -/
structure Geometry (P : Finset ℂ) (a : ℕ) (q R B : ℝ) : Prop where
  general : General P
  size : 4 ≤ a
  dia : ∀ x ∈ P, ∀ y ∈ P, ‖x-y‖ ≤ B
  radius : 0 < R
  unit : R ≤ 1
  wide : 1 ≤ B
  positive : 0 < q
  width : 4 * a * a * (q * B) ≤ R
  tiny : 64 * q ≤ R
  angle : q^2 ≤ (a:ℝ)⁻¹
  short : (R/2)^2 ≤ (a:ℝ)⁻¹

theorem Geometry.two (g : Geometry P a q R B) : 2 ≤ a := by have := g.size; omega
theorem Geometry.qle (g : Geometry P a q R B) : 2*q ≤ 1 := by linarith [g.tiny,g.unit]
theorem Geometry.one (g : Geometry P a q R B) : q ≤ 1 := by linarith [g.qle]
theorem Geometry.inv (g : Geometry P a q R B) : (a:ℝ)⁻¹ ≤ 1/4 := by
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast g.size)

def little (D : Finset ℂ) (a : ℕ) (q : ℝ) (t : ℂ → ℝ) (d : ℂ) : Prop :=
  2 * (a:ℝ)⁻¹ * count D q t d < 1

theorem little_card (h : little D a q t d) (ha : 2 ≤ a) :
    (outerBall D q t d).card ≤ a := by
  have hp : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  unfold little count at h
  have he := mul_lt_mul_of_pos_left h hp
  rw [← mul_assoc,← mul_assoc,mul_comm (a:ℝ) 2,mul_assoc 2 (a:ℝ),
    mul_inv_cancel₀ hp.ne'] at he
  exact_mod_cast (show ((outerBall D q t d).card:ℝ) ≤ a by linarith)

def neighbors (P : Finset ℂ) (t : ℂ → ℝ) (R : ℝ) (d x : ℂ) : Finset ℂ :=
  P.filter fun y => R/2 < ‖y-x‖ ∧ fan x y ∈ innerBall (codes P) t d

theorem mem_neighbors :
    y ∈ neighbors P t R d x ↔
    y ∈ P ∧ R/2 < ‖y-x‖ ∧ fan x y ∈ innerBall (codes P) t d := mem_filter

theorem not_own (P : Finset ℂ) (t : ℂ → ℝ) (hR : 0 < R) (d x : ℂ) :
    x ∉ neighbors P t R d x := by
  intro h
  have he := (mem_neighbors.mp h).2.1
  simp at he
  linarith

theorem links_row (he : (x,y) ∈ links P A r t R d) :
    y ∈ neighbors P t R d x := by
  obtain ⟨hl,hc⟩ := mem_edges.mp ((links_edges ..) he)
  obtain ⟨⟨_,hy,_⟩,hlen⟩ := mem_long.mp hl
  refine mem_neighbors.mpr ⟨hy,?_,?_⟩
  · rw [norm_sub_rev]; exact hlen
  · rw [fan,code_sub_swap]; exact hc

theorem links_admit (he : (x,y) ∈ links P A r t R d) (hx : x ∈ A) :
    r x ≤ t d := (mem_filter.mp he).2.2.1 hx

theorem links_large (h : Packing (codes P) T a q t) (g : Geometry P a q R B)
    (hd : d ∈ T) (hl : ¬ little (codes P) a q t d)
    {E : Finset (ℂ × ℂ)} (he : E ⊆ links P A r t R d) (z : ℂ → ℝ) :
    form E z ≤ 2 * price (codes P) a q t d * mass P z := by
  obtain ⟨hi,hi'⟩ := inverse_bounds g.two
  have hk := price_large (h.count_two g.positive g.one hd) hi.le hi' (le_of_not_gt hl)
  have hs := h.strip hd g.general g.two g.radius g.positive g.dia g.width z
  have hcap : budget P (t d/q) a d ≤ (1 - (a:ℝ)⁻¹) * price (codes P) a q t d := hk
  apply le_trans (form_mono (he.trans (links_edges ..)) z)
  apply le_of_mul_le_mul_left _ (show 0 < 1 - (a:ℝ)⁻¹ by linarith)
  linarith [mul_le_mul_of_nonneg_right hcap (mass_nonneg P z)]

end Directions.BandGap.Sift
