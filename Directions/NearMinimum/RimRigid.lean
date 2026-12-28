module

public import Directions.NearMinimum.RimMirror

/-!
# Rigidity of the oriented ratio

The two selected rim points whose squares have missing negatives are
exactly 1 and d. Rotations must respect their orientation. Reflections
reduce to rotations using the bisector symmetry on the parameter space.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace EvenRim

open Pentagon Symmetry

variable {a : ℕ} {d e x c : ℂ} {f g : ℂ → Bool} {F : PlaneMap}

theorem maps_boundary (hF : F 0 = 0) (he : (shape a f).image F = shape a g)
    (ho : Odd a) (hx : x ∈ boundary a f) : F x ∈ boundary a g := by
  have hmem : F x ∈ shape a g := by rw [← he];exact mem_image_of_mem _ (mem_insert_of_mem hx)
  exact (mem_insert.mp hmem).resolve_left (fun h =>
    unit_ne (boundary_unit ho f _ hx) (F.injective (h.trans hF.symm)))

theorem pick_sign (ho : Odd a) (hx : x ∈ roots a)
    (he : pick f x ∈ boundary a g) : f x = g x := by
  obtain ⟨y,hy,he⟩ := mem_image.mp he
  have := pick_eq ho hy hx he
  subst y
  have hn := unit_ne (roots_unit ho.pos hx)
  have hne : -x ≠ x := fun e => hn (neg_eq_self.mp e)
  cases ef : f x <;> cases eg : g x <;> simp [pick,ef,eg,hne,hne.symm] at he ⊢

theorem Normal.first_mem (hf : Normal a d f) (ho : Odd a) : 1 ∈ boundary a f :=
  mem_image.mpr ⟨1,one_mem_roots ho.pos,by simp [pick,hf.start]⟩

theorem Normal.last_mem (hf : Normal a d f) (ho : Odd a) : d ∈ boundary a f :=
  mem_image.mpr ⟨d,top_mem hf.top,by simp [pick,hf.at_d (step ho hf.top)]⟩

theorem Normal.endpoint (hf : Normal a d f) (ho : Odd a) (hx : x ∈ boundary a f)
    (hm : -(x^2) ∉ codes (shape a f)) : x = 1 ∨ x = d := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [pick_sq] at hm
  have hv : y^2 ∈ lost a f := mem_filter.mpr ⟨sq_mem ho hy,hm⟩
  rw [hf.gaps ho,mem_insert,mem_singleton] at hv
  rcases hv with h|h
  · have he := sq_inj ho hy (one_mem_roots ho.pos) (h.trans (one_pow 2).symm)
    exact Or.inl (by simp [pick,he,hf.start])
  have he := sq_inj ho hy (top_mem hf.top) h
  exact Or.inr (by simp [pick,he,hf.at_d (step ho hf.top)])

theorem rotate_endpoint (ho : Odd a) (hc : c ≠ 0) (hu : ‖c‖ = 1)
    (hg : Normal a e g) (he : (shape a f).image (rotation c) = shape a g)
    (hx : x ∈ boundary a f) (hm : x^2 ∈ lost a f) : c*x = 1 ∨ c*x = e := by
  have hb := maps_boundary (by rw [rotation_apply hc,mul_zero]) he ho hx
  rw [rotation_apply hc] at hb
  refine hg.endpoint ho hb ?_
  rw [← he]
  intro hv
  obtain ⟨u,h1,v,h2,hn,ht⟩ := mem_codes.mp hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h1
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h2
  rw [rotation_apply hc,rotation_apply hc,← mul_sub,code_mul,code_unit hu,mul_pow,← mul_neg] at ht
  exact (mem_filter.mp hm).2 (mem_codes.mpr ⟨_,hi,_,hj,ne_of_apply_ne _ hn,
    mul_left_cancel₀ (pow_ne_zero _ hc) ht⟩)

theorem rotation_unique (ho : Odd a) (hc : c ≠ 0) (hf : Normal a d f) (hg : Normal a e g)
    (he : (shape a f).image (rotation c) = shape a g) :
    d = e ∧ ∀ x ∈ roots a, f x = g x := by
  have h0 : rotation c 0 = 0 := by rw [rotation_apply hc,mul_zero]
  have hu := boundary_unit ho g _ (maps_boundary h0 he ho (hf.first_mem ho))
  rw [rotation_apply hc,mul_one] at hu
  have h1 := rotate_endpoint ho hc hu hg he (hf.first_mem ho) (by rw [one_pow];exact (lost_iff ho).mpr hf.first)
  have hd := rotate_endpoint ho hc hu hg he (hf.last_mem ho) ((lost_iff ho).mpr hf.last)
  rw [mul_one] at h1
  rcases h1 with rfl|rfl
  · rw [one_mul] at hd
    refine ⟨hd.resolve_left (top_ne hf.top),?_⟩
    intro x hx
    have h := maps_boundary h0 he ho (pick_mem f hx)
    rw [rotation_apply hc,one_mul] at h
    exact pick_sign ho hx h
  have hne : c*d ≠ c := fun h => top_ne hf.top (mul_left_cancel₀ hc (h.trans (mul_one _).symm))
  have hi := inv_eq_of_mul_eq_one_right (hd.resolve_right hne)
  have hs := (mem_filter.mp hf.top).2
  rw [← hi,inv_im ho (mem_filter.mp hg.top).1] at hs
  exact ((neg_neg_of_pos (mem_filter.mp hg.top).2).not_gt hs).elim

theorem rigid (ho : Odd a) (ha : 5 ≤ a) (hf : Normal a d f) (hg : Normal a e g)
    (hn : d ≠ exceptional a) (he : affineClass (shape a f) = affineClass (shape a g)) :
    d = e ∧ ((∀ x ∈ roots a, f x = g x) ∨ (∀ x ∈ roots a, mirror d f x = g x)) := by
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  have hi := (hf.interior ho ha hn).image_affine F
  rw [hF] at hi
  have h0 := centre_only ho hi
  have hc : F 1 ≠ 0 := h0 ▸ F.injective.ne one_ne_zero
  rcases orthogonal F h0 (by rw [boundary_card ho f];omega)
    (boundary_unit ho f) (fun _ hz => boundary_unit ho g _ (maps_boundary h0 hF ho hz)) with h|h
  · rw [h] at hF
    obtain ⟨hd,hr⟩ := rotation_unique ho hc hf hg hF
    exact ⟨hd,Or.inl hr⟩
  have hd := (step ho hf.top).nz
  have hc' := div_ne_zero hc hd
  have hv : (shape a (mirror d f)).image (rotation (F 1/d)) = shape a g := by
    rw [← mirror_image ho hf.top,image_image,← hF]
    apply image_congr
    intro z _
    rw [Function.comp_apply,reflection_apply hd,rotation_apply hc',← mul_assoc,div_mul_cancel₀ _ hd]
    exact (reflection_apply hc z).symm.trans (congrArg (fun G : PlaneMap => G z) h.symm)
  obtain ⟨ht,hr⟩ := rotation_unique ho hc' (hf.mirror_normal ho) hg hv
  exact ⟨ht,Or.inr hr⟩

end EvenRim

end Directions
