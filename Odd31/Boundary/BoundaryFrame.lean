/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundaryChart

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

def sectionLine (P : Finset ℂ) (x y : ℂ) := P.filter (fun z => det (y-x) (z-x)=0)

theorem mem_section : z ∈ sectionLine P x y ↔ z ∈ P ∧ det (y-x) (z-x)=0 := mem_filter

theorem transverse (hp : ¬Collinear ℝ (P : Set ℂ)) (hn : x ≠ y) :
    ∃ z∈P, det (y-x) (z-x) ≠ 0 := by
  by_contra! h
  apply hp
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨x,y-x,?_⟩
  intro z hz
  by_cases he : z=x
  · exact ⟨0,by rw [zero_smul,zero_vadd,he]⟩
  have hu := sub_ne_zero.mpr hn.symm
  have hv := sub_ne_zero.mpr he
  obtain ⟨t,ht⟩ := (code_eq_iff hv hu).mp ((code_eq_iff_det hu hv).mpr (h z hz)).symm
  exact ⟨t,by rw [vadd_eq_add,ht,sub_add_cancel]⟩

theorem collinear_zero (hc : Collinear ℝ (Q : Set ℂ)) (hx : x ∈ Q)
    (hy : y ∈ Q) (hz : z ∈ Q) : det (y-x) (z-x) = 0 := by
  by_cases h₁ : x=y
  · simp [det,h₁]
  by_cases h₂ : x=z
  · simp [det,h₂]
  rw [← code_eq_iff_det (sub_ne_zero.mpr (Ne.symm h₁)) (sub_ne_zero.mpr (Ne.symm h₂)),
    ← collinear_iff_code h₁ h₂]
  exact hc.subset (Set.insert_subset hx (Set.insert_subset hy (Set.singleton_subset_iff.mpr hz)))

theorem normalized_frame (hp : ¬Collinear ℝ (P : Set ℂ)) (hn : x ≠ y) :
    ∃ F : PlaneMap, F x=0 ∧ F y=1 ∧ I∈P.image F ∧
      ∀ p, (F p).im=0 ↔ det (y-x) (p-x)=0 := by
  obtain ⟨z,hz,ht⟩ := transverse hp hn
  let G := changeAxes (y-x).re (z-x).re (y-x).im (z-x).im x.re x.im (by rw [mul_comm (z-x).re]; exact ht)
  have hg (w : ℂ) : det (y-x) (G w - x) = det (y-x) (z-x) * w.im := by
    simp [det,G]
    ring
  refine ⟨G.symm,G.symm_apply_eq.mpr (by apply Complex.ext <;> simp [G]),
    G.symm_apply_eq.mpr (by apply Complex.ext <;> simp [G]),
    mem_image.mpr ⟨z,hz,G.symm_apply_eq.mpr (by apply Complex.ext <;> simp [G])⟩,?_⟩
  intro p
  have hh := hg (G.symm p)
  rw [G.apply_symm_apply] at hh
  rw [hh,mul_eq_zero,or_iff_right ht]

theorem frame_count (F : PlaneMap) (hf : ∀ p, (F p).im=0 ↔ det (y-x) (p-x)=0) :
    (base (P.image F)).card = (sectionLine P x y).card ∧
    (params (P.image F)).card = P.card - (sectionLine P x y).card := by
  have he : (base (P.image F)).card = (sectionLine P x y).card := by
    rw [base_card]
    have he' : (P.image F).filter (fun z => z.im=0) = (sectionLine P x y).image F := by
      ext z
      constructor
      · intro hz
        obtain ⟨hz,he⟩ := mem_filter.mp hz
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
        exact mem_image_of_mem _ (mem_filter.mpr ⟨hp,(hf _).mp he⟩)
      intro hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hp).1,(hf _).mpr (mem_filter.mp hp).2⟩
    rw [he',card_image_of_injective _ F.injective]
  have hh := sizes (P.image F)
  rw [he,card_image_of_injective _ F.injective] at hh
  exact ⟨he,by omega⟩


end Boundary


end Directions.Critical
