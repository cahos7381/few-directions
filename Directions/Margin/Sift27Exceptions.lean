module

public import Directions.Margin.Sift27Debit

/-!
# The quadratic estimates after deleting repeated-label exceptions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R B : ℝ} {t : ℂ → ℝ} {d e b : ℂ}
variable {s : ℂ → ℂ} {r : ℂ → ℝ} {Y : ℂ → Finset ℂ} {x y z : ℂ}
variable {E F : Finset (ℂ × ℂ)}

def failures (P A T : Finset ℂ) (a : ℕ) (q R : ℝ)
    (s : ℂ → ℂ) (r t : ℂ → ℝ) :=
  (A ×ˢ A).filter fun w => ∃ d ∈ T, little (codes P) a q t d ∧
    w ∈ links P A r t R d ∧ ¬(fan (s w.1) w.2 ∈ absent P q t R d w.1 ∧
      fan (s w.1) (s w.2) ∈ absent P q t R d w.1)

def removeBoth (F : Finset (ℂ × ℂ)) := F ∪ F.image Prod.swap

def remaining (P A : Finset ℂ) (r t : ℂ → ℝ) (R : ℝ)
    (F : Finset (ℂ × ℂ)) (d : ℂ) :=
  links P A r t R d \ removeBoth F

theorem remaining_sub (P A : Finset ℂ) (r t : ℂ → ℝ) (R : ℝ)
    (F : Finset (ℂ × ℂ)) (d : ℂ) :
    remaining P A r t R F d ⊆ links P A r t R d := sdiff_subset

theorem remaining_symm (he : (x,y) ∈ remaining P A r t R F d) :
    (y,x) ∈ remaining P A r t R F d := by
  obtain ⟨hxy,hnot⟩ := mem_sdiff.mp he
  refine mem_sdiff.mpr ⟨links_swap hxy,?_⟩
  intro h
  rcases mem_union.mp h with hf|hf
  · exact hnot (mem_union_right _ (mem_image.mpr ⟨(y,x),hf,rfl⟩))
  · obtain ⟨w,hw,heq⟩ := mem_image.mp hf
    have heq' : w = (x,y) := by simpa using congrArg Prod.swap heq
    exact hnot (mem_union_left _ (heq' ▸ hw))

theorem remaining_saved (hd : d ∈ T) (hl : little (codes P) a q t d)
    (A : Finset ℂ) (s : ℂ → ℂ) (r : ℂ → ℝ) (R : ℝ) :
    Saved P A s q t R d (remaining P A r t R (failures P A T a q R s r t) d) := by
  intro x hx y hy he
  obtain ⟨hxy,hnot⟩ := mem_sdiff.mp he
  by_contra hh
  exact hnot (mem_union_left _ (mem_filter.mpr
    ⟨mem_product.mpr ⟨hx,hy⟩,d,hd,hl,hxy,hh⟩))

theorem remaining_bound (g : Geometry P a q R B) (h : Packing (codes P) T a q t)
    (hr : Rows P A a q R s r Y) (hd : d ∈ T)
    (z : ℂ → ℝ) (hz : ∀ p ∈ P \ A, z p = 0) :
    form (remaining P A r t R (failures P A T a q R s r t) d) z ≤
      2 * price (codes P) a q t d * mass P z := by
  let F := failures P A T a q R s r t
  have he := remaining_sub P A r t R F d
  by_cases hl : little (codes P) a q t d
  · exact debit_bound (he.trans ((links_edges ..).trans (edges_subset ..)))
      (fun x y h => remaining_symm h) hz
      (fun x hx => row_price g h hr hd hl he (remaining_saved hd hl A s r R) hx)
  · exact links_large h g hd hl he z

end Directions.BandGap.Sift
