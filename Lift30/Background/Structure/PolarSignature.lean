module

public import Lift30.Background.Structure.PolarLocks

/-!
# Deciding affine equivalence of regular polygons with two extra points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Symmetry

variable {P Q A B : Finset ℂ} {x p q : ℂ} {h l : ℕ} {F : PlaneMap}

def direct (P : Finset ℂ) (x : ℂ) := P.image (· / x)
def conjugate (P : Finset ℂ) := P.image conj
def readings (P : Finset ℂ) (x : ℂ) : Finset (Finset ℂ) :=
  {direct P x,conjugate (direct P x)}

/-- Send either pole to 1 by complex division, optionally conjugating.
There are at most four readings, all in the original affine class. -/
def signature (P : Finset ℂ) :=
  (P.filter (fun x => x ≠ 0 ∧ ‖x‖ ≠ 1)).biUnion (readings P)

theorem mem_signature : Q ∈ signature P ↔
    ∃ x ∈ P, (x ≠ 0 ∧ ‖x‖ ≠ 1) ∧ (Q = direct P x ∨ Q = conjugate (direct P x)) := by
  simp only [signature,mem_biUnion,mem_filter,readings,mem_insert,mem_singleton]
  exact ⟨fun ⟨x,⟨hx,hn⟩,he⟩ => ⟨x,hx,hn,he⟩,fun ⟨x,hx,hn,he⟩ => ⟨x,⟨hx,hn⟩,he⟩⟩

theorem conjugate_class (Q : Finset ℂ) : affineClass (conjugate Q) = affineClass Q := by
  have h : conjugate Q = Q.image (reflection 1) := by
    apply image_congr
    intro z _
    rw [reflection_apply one_ne_zero,one_mul]
  rw [h,affineClass_image]

theorem direct_class (P : Finset ℂ) (hx : x ≠ 0) : affineClass (direct P x) = affineClass P := by
  have h : direct P x = P.image (rotation x⁻¹) := by
    apply image_congr
    intro z _
    change z/x = _
    rw [rotation_apply (inv_ne_zero hx),div_eq_mul_inv,mul_comm]
  rw [h,affineClass_image]

theorem class_of_mem (hq : Q ∈ signature P) : affineClass Q = affineClass P := by
  obtain ⟨x,_,hx,e⟩ := mem_signature.mp hq
  rcases e with rfl|rfl
  · exact direct_class P hx.1
  rw [conjugate_class,direct_class P hx.1]

theorem readings_map (f : PoleIso F) (P : Finset ℂ) (x : ℂ) :
    readings (P.image F) (F x) = readings P x := by
  have hn : F 1 ≠ 0 := f.zero ▸ F.injective.ne one_ne_zero
  rcases f.form with h|h
  · have he : direct (P.image F) (F x) = direct P x := by
      rw [direct,direct,image_image]
      apply image_congr
      intro a _
      change F a / F x = a/x
      rw [h,rotation_apply hn,rotation_apply hn,mul_div_mul_left _ _ hn]
    rw [readings,he,readings]
  have he : direct (P.image F) (F x) = conjugate (direct P x) := by
    rw [direct,direct,conjugate,image_image,image_image]
    apply image_congr
    intro a _
    change F a / F x = conj (a/x)
    rw [h,reflection_apply hn,reflection_apply hn,mul_div_mul_left _ _ hn,map_div₀]
  have hc : conjugate (conjugate (direct P x)) = direct P x := by
    rw [conjugate,conjugate,image_image]
    exact image_congr (g := id) (s := direct P x) (fun _ _ => conj_conj _) |>.trans image_id
  rw [readings,he,hc,readings,pair_comm]

theorem signature_map (f : PoleIso F) (P : Finset ℂ) :
    signature (P.image F) = signature P := by
  ext Q
  rw [signature,mem_biUnion,signature,mem_biUnion]
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨hy,hn,ho⟩ := mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [f.norm] at ho
    exact ⟨x,mem_filter.mpr ⟨hx,fun e => hn (by rw [e,f.zero]),ho⟩,
      by rwa [readings_map f] at he⟩
  rintro ⟨x,hx,he⟩
  obtain ⟨hx,hn,ho⟩ := mem_filter.mp hx
  exact ⟨F x,mem_filter.mpr ⟨mem_image_of_mem F hx,
    fun e => hn (F.injective (e.trans f.zero.symm)),by rwa [f.norm]⟩,by rwa [readings_map f]⟩

theorem shape (a : Hidden.Pair P A p h) :
    ∀ z ∈ P, z = p ∨ z = -p ∨ ‖z‖ = 1 := by
  intro z hz
  rw [a.eq,mem_insert,mem_insert] at hz
  exact hz.elim (fun h => Or.inr (Or.inl h)) (fun h => h.imp_right fun e => Or.inr (a.unit e))

theorem classify (a : Hidden.Pair P A p h) (b : Hidden.Pair Q B q l) :
    affineClass P = affineClass Q ↔ signature P = signature Q := by
  constructor
  · intro h
    obtain ⟨F,hF⟩ := affineClass_eq_iff.mp h
    have hc : 7 ≤ A.card := by have := a.large;have := a.poly.dense;omega
    have hi := pole_iso a.sub hc (fun _ hx => a.unit hx) (shape b) hF
    rw [←hF,signature_map hi]
  intro h
  have hr : direct P p ∈ signature P := mem_signature.mpr ⟨p,a.plus,⟨a.nz,a.off⟩,Or.inl rfl⟩
  exact (class_of_mem hr).symm.trans (class_of_mem (h ▸ hr))

end Polar

end Directions
