module

public import Directions.NearMinimum.SpreadRays

/-!
# Transporting conic counts and line stabbing through an arbitrary affine map
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}
    {d₁ : ℕ → Tri} {h : ℕ} {f : Form} {wgt : ℂ → ℕ}
    {g : ℕ}
    {F₀ : PlaneMap} {Z : Finset (Submodule ℝ ℂ)}

theorem pull_form (F : PlaneMap) (f : Form) : ∃ r : Form, ∀ p, f.eval (F p) = r.eval p := by
  refine ⟨⟨f.u*(F.linear 1).re+f.v*(F.linear 1).im,
    f.u*(F.linear Complex.I).re+f.v*(F.linear Complex.I).im,f.eval (F 0)⟩,?_⟩
  intro p
  rw [affine_coords F p]
  simp only [Form.eval,add_re,add_im,smul_re,smul_im,smul_eq_mul]
  ring

theorem Local.move (hl : Local I d₁ p h) (F : PlaneMap) :
    Local I (fun i => (d₁ i).move F) (F p) h := by
  intro f hf
  obtain ⟨r,he⟩ := pull_form F f
  apply le_trans _ (hl r ((he p).symm.trans hf))
  apply card_le_card
  intro i hi
  obtain ⟨hi,x,hx,y,hy,hxy⟩ := mem_filter.mp hi
  rw [Tri.move_pts] at hx hy
  obtain ⟨x,h₁,rfl⟩ := mem_image.mp hx
  obtain ⟨y,h₂,rfl⟩ := mem_image.mp hy
  rw [he,he] at hxy
  exact mem_filter.mpr ⟨hi,x,h₁,y,h₂,hxy⟩

theorem Stabbing.move (hl : Stabbing I d₁ O h) (F : PlaneMap) :
    Stabbing I (fun i => (d₁ i).move F) (O.image F) h := by
  obtain ⟨w,hw,ht⟩ := hl
  refine ⟨fun p => w (F.symm p),?_,?_⟩
  · intro p hp
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hp
    simpa only [F.symm_apply_apply] using (hw p hp').move F
  rw [sum_image F.injective.injOn,card_image_of_injective _ F.injective]
  simpa only [F.symm_apply_apply] using ht

theorem trace_move {a : Diagram (P.image F₀) I} (hd : a.d = fun i => (d₁ i).move F₀)
    (V : ℕ → Finset ℂ) (X : Finset ℂ) :
    joint a (moved F₀ V) (X.image F₀) = onTrace I d₁ V X := by
  have he : support a (X.image F₀) = contained I d₁ X := by
    ext i
    simp only [support,contained,mem_filter,hd,Tri.move_pts,image_subset_image_iff F₀.injective]
  rw [joint,he]
  apply sum_congr rfl
  intro i _
  rw [restrictTo,moved,←image_inter _ _ F₀.injective,card_image_of_injective _ F₀.injective]

theorem trace_back {a : Diagram (P.image F₀) I} (hd : a.d = fun i => (d₁ i).move F₀)
    (V : ℕ → Finset ℂ) (hx : X ⊆ P.image F₀) (he : OnConic X) :
    ∃ Y ⊆ P, OnConic Y ∧ joint a (moved F₀ V) X = onTrace I d₁ V Y := by
  refine ⟨X.image F₀.symm,(image_subset_image hx).trans (by rw [image_affine_symm]),
    he.image_affine _,?_⟩
  have h := trace_move hd V (X.image F₀.symm)
  rwa [show (X.image F₀.symm).image F₀ = X from image_affine_symm F₀.symm X] at h

end Spread

end Views

end Directions
