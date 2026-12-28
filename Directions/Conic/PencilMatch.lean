module

public import Directions.Conic.PencilBudget

/-!
# From repeated canonical observation points to a single real homothety
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Directions.ViewPencils
open Grid

variable {D : Finset ℝ} {L R : ℕ} {u v w e f g : ℝ}

open Wiring
variable {P X Y : Finset ℂ} {a b c p q x y : ℂ}

def compare (a b x y p : ℂ) := restore x y (atBase a b p)

theorem compare_formula (a b x y p : ℂ) :
    compare a b x y p = x + ((y.re-x.re)/(b.re-a.re)) • (p-a) := by
  apply Complex.ext <;> simp only [compare,restore,atBase,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,Complex.sub_re,Complex.sub_im,smul_eq_mul] <;> ring

theorem compare_left (a b x y : ℂ) : compare a b x y a = x := by
  simp [compare_formula]

theorem compare_right (hab : a.re≠b.re) (hxy : x.re≠y.re)
    (he : slope a b=slope x y) : compare a b x y b = y := by
  rw [compare_formula,Corners.ratio hab,Corners.ratio hxy] at *
  have h := (div_eq_div_iff (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hxy.symm)).mp he
  apply Complex.ext
  · simp only [Complex.add_re,Complex.smul_re,Complex.sub_re,smul_eq_mul]
    field_simp
    ring
  simp only [Complex.add_im,Complex.smul_im,Complex.sub_im,smul_eq_mul]
  field_simp
  linear_combination h

theorem compare_common (hxy : x.re≠y.re)
    (hs : X ⊆ P) (ht : Y ⊆ P) :
    (X.image (atBase a b) ∩ Y.image (atBase x y)).card ≤
    (P.filter fun p => compare a b x y p ∈ P).card := by
  apply card_le_card_of_surjOn (atBase a b)
  intro z hz
  obtain ⟨hx,hy⟩ := mem_inter.mp hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,he⟩ := mem_image.mp hy
  refine ⟨p,mem_filter.mpr ⟨hs hp,?_⟩,rfl⟩
  rw [compare,←he,restore_atBase hxy]
  exact ht hq

theorem overlap_motion (hab : a.re≠b.re) (hxy : x.re≠y.re) (hax : a≠x)
    (he : slope a b=slope x y) (hs : X ⊆ P) (ht : Y ⊆ P) :
    ∃ r : ℝ, r ≠ 0 ∧ ∃ m : ℂ,
      (m+r•a=x ∧ m+r•b=y ∧ m+r•a≠a) ∧
      (X.image (atBase a b) ∩ Y.image (atBase x y)).card ≤
        (P.filter fun p => m+r•p ∈ P).card := by
  let r := (y.re-x.re)/(b.re-a.re)
  have hm : ∀ p, (x-r•a)+r•p=compare a b x y p := by
    intro p
    rw [compare_formula,smul_sub]
    unfold r
    abel
  refine ⟨r,div_ne_zero (sub_ne_zero.mpr hxy.symm) (sub_ne_zero.mpr hab.symm),
    x-r•a,?_,?_⟩
  · rw [hm,hm,compare_left,compare_right hab hxy he]
    exact ⟨rfl,rfl,hax.symm⟩
  simpa only [hm] using compare_common (a:=a) (b:=b) hxy hs ht

end Directions.ViewPencils
