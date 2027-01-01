/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundaryFrame

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace Boundary

open Complex
variable {p q u v w : ℂ} {A : Finset ℝ} {r s k m K : ℕ} {t : ℝ}

def Rows (P : Finset ℂ) : Prop := ∀ p∈P, p.im=0 ∨ p.im=1 ∨ p.im= -1
def Axial (P : Finset ℂ) : Prop := ∀ p∈P, p.im=0 ∨ p.re=0

theorem off_axis (h₀ : I∈P) (hc : Collinear ℝ (params P : Set ℂ))
    (hz : z ∈ params P) (hz' : z.re ≠ 1) :
    ∃ G : PlaneMap, (∀ p, (G p).im=p.im) ∧ Axial (P.image G) := by
  let t := z.im/(1-z.re)
  have ht (w : ℂ) (hw : w∈params P) : w.im = t * (1-w.re) := by
    have he := collinear_zero hc (unit_param h₀) hz hw
    simp only [det,sub_re,sub_im,one_re,one_im,sub_zero] at he
    unfold t
    rw [div_mul_eq_mul_div,eq_div_iff (sub_ne_zero.mpr (Ne.symm hz'))]
    linarith
  let G := changeAxes 1 t 0 1 (-t) 0 (by norm_num)
  have hg (p : ℂ) : (G p).im=p.im := by simp [G]
  refine ⟨G,hg,?_⟩
  intro p hp
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hp
  by_cases h : p.im=0
  · exact Or.inl ((hg p).trans h)
  right
  have hh := ht (dual p) (mem_image_of_mem dual (show p ∈ off P from mem_filter.mpr ⟨hp',h⟩))
  simp only [dual] at hh
  field_simp at hh
  simp [G]
  linarith

theorem growth_chart (hg : Growth r K) (hI : I ∈ P)
    (hc : (angles P).card ≤ (base P).card + r*(params P).card)
    (hl : K*(params P).card < (base P).card) :
    ∃ G : PlaneMap, (∀ p, (G p).im=p.im) ∧ (Axial (P.image G) ∨ Rows (P.image G)) := by
  by_cases hs : ∃ z∈params P, z.re ≠ 1 ∧ z.re ≠ -1
  · have hcol : Collinear ℝ (params P : Set ℂ) :=
      by_contra fun hn => hl.not_ge (hg (unit_param hI) (fun _ => nonzero)
        (fun _ => near_map hI hc) hn hs)
    obtain ⟨z,hz,hh,_⟩ := hs
    obtain ⟨G,hG,hx⟩ := off_axis hI hcol hz hh
    exact ⟨G,hG,Or.inl hx⟩
  refine ⟨AffineEquiv.refl ℝ ℂ,fun _ => rfl,Or.inr ?_⟩
  change Rows (P.image id)
  rw [image_id]
  intro z hz
  by_cases hn : z.im=0
  · exact Or.inl hn
  right
  by_contra! hu
  apply hs
  refine ⟨dual z,mem_image_of_mem dual (show z∈off P from mem_filter.mpr ⟨hz,hn⟩),?_,?_⟩
  · exact fun h => hu.1 (by simpa only [dual,inv_inv,inv_one] using congrArg Inv.inv h)
  exact fun h => hu.2 (by simpa only [dual,inv_inv,inv_neg,inv_one] using congrArg Inv.inv h)

theorem growth_line (hg : Growth r K) (hp : ¬Collinear ℝ (P : Set ℂ))
    (hx : x∈P) (hy : y∈P) (hn : x ≠ y)
    (hc : (lines P).card ≤ (sectionLine P x y).card + r*(P.card-(sectionLine P x y).card) + 1)
    (hl : K*(P.card-(sectionLine P x y).card) < (sectionLine P x y).card) :
    ∃ F : PlaneMap, (∀ p, (F p).im=0 ↔ det (y-x) (p-x)=0) ∧
      (Axial (P.image F) ∨ Rows (P.image F)) := by
  obtain ⟨F,h₀,h₁,hI,hF⟩ := normalized_frame hp hn
  obtain ⟨he,hs⟩ := frame_count (P:=P) F hF
  have hh : code 1 ∈ codes (P.image F) := by
    have hu := code_sub_mem (mem_image_of_mem F hy) (mem_image_of_mem F hx)
      (F.injective.ne hn.symm)
    rwa [h₀,h₁,sub_zero] at hu
  have ht := angles_exact hh
  rw [card_lines_affine] at ht
  obtain ⟨G,hG,h⟩ := growth_chart hg hI (by rw [he,hs];omega) (by rwa [he,hs])
  refine ⟨F.trans G,fun p => ?_,?_⟩
  · rw [AffineEquiv.trans_apply,hG,hF]
  rw [image_image] at h
  exact h


end Boundary


end Directions.Critical
