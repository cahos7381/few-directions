module

public import Directions.NearMinimum.SecantModel

/-!
# Rigidity of the balanced single-pole model

First the conic, then the order of the old direction set and the
norm of the pole recover h and r. After those normalizations only
the axial reflection remains.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Solo

open Chord Twin Apex Symmetry

variable {h r j s : ℕ} {D E : Finset ℂ} {F : PlaneMap} {p x : ℂ}

theorem scale_unique (a : Short h r) (b : Short h s)
    (he : ‖pole h r‖ = ‖pole h s‖) : r = s := by
  have hf (u : ℕ) (c : Short h u) : ‖pole h u‖ = 1/(bisector h u).re := by
    rw [pole,norm_div,c.unit,norm_real,Real.norm_eq_abs,abs_of_pos c.re_pos]
  rw [hf _ a,hf _ b,div_eq_div_iff a.re_pos.ne' b.re_pos.ne',one_mul,one_mul] at he
  have ha := a.stop
  have hb := b.stop
  rcases lt_trichotomy r s with e|e|e
  · exact ((b.arg_lt (show r < 2*h by omega)).mpr (Or.inl e)).ne he |>.elim
  · exact e
  exact ((a.arg_lt (show s < 2*h by omega)).mpr (Or.inl e)).ne he.symm |>.elim

theorem Form.maps (f : Form h r D) (g : Form j s E)
    (he : (figure h r D).image F = figure j s E) :
    PoleIso F ∧ F (pole h r) = pole j s ∧ (rim h r D).image F = rim j s E := by
  have hq : ∀ z ∈ figure j s E, z = pole j s ∨ z = -(pole j s) ∨ ‖z‖ = 1 := by
    intro z hz
    exact solo_shape g.pos _ z (insert_subset_insert _ g.balanced.sub hz)
  have hc := f.dense
  have hl := f.large
  have hf := pole_iso (subset_insert (pole h r) (rim h r D)) (by omega)
    (fun _ hx => roots_unit f.pos (f.balanced.sub hx)) hq he
  have hp : F (pole h r) = pole j s := by
    have hm := mem_image_of_mem F (mem_insert_self (pole h r) (rim h r D))
    change F (pole h r) ∈ (figure h r D).image F at hm
    rw [he,figure,mem_insert] at hm
    exact hm.resolve_right fun hx => f.external.off
      ((hf.norm _).symm.trans (roots_unit g.pos (g.balanced.sub hx)))
  have hn : F (pole h r) ∉ (rim h r D).image F :=
    by
      intro hx
      obtain ⟨x,hx,e⟩ := mem_image.mp hx
      exact f.balanced.not_mem ((F.injective e) ▸ hx)
  rw [hp] at hn
  rw [figure,figure,image_insert,hp] at he
  have hm := congrArg (fun A : Finset ℂ => A.erase (pole j s)) he
  exact ⟨hf,hp,by simpa only [erase_insert hn,erase_insert g.balanced.not_mem] using hm⟩

theorem Form.parameters (f : Form h r D) (g : Form j s E)
    (he : affineClass (figure h r D) = affineClass (figure j s E)) : h = j ∧ r = s := by
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  obtain ⟨a,hp,ha⟩ := f.maps g hF
  have hc := card_lines_affine F (rim h r D)
  rw [ha,card_lines,card_lines,g.regular.card g.pos,f.regular.card f.pos] at hc
  subst j
  exact ⟨rfl,scale_unique f.toShort g.toShort ((a.norm _).symm.trans (congrArg norm hp))⟩

theorem pole_isometry (a : PoleIso F) (hp : p ≠ 0) (hp' : F p = p) :
    (∀ x, F x = x) ∨ (∀ x, F x = mirror p x) := by
  have hn : F 1 ≠ 0 := a.zero ▸ F.injective.ne one_ne_zero
  rcases a.form with e|e
  · left
    rw [e,rotation_apply hn] at hp'
    intro x
    rw [e,rotation_apply hn,mul_right_cancel₀ hp (hp'.trans (one_mul p).symm),one_mul]
  right
  rw [e,reflection_apply hn] at hp'
  have hz : conj p ≠ 0 := by simpa using hp
  intro x
  rw [e,reflection_apply hn,(eq_div_iff hz).mpr hp']
  rfl

theorem mirror_set {A : Finset ℂ} (hp : p ≠ 0) (hm : ∀ x ∈ A, mirror p x ∈ A) :
    A.image (mirror p) = A :=
  eq_of_subset_of_card_le (image_subset_iff.mpr hm)
    (card_image_of_injective _ (mirror_map hp)).ge

theorem head_image (a : Short h r) :
    (heads h (pole h r)).image (mirror (pole h r)) = heads h (pole h r) :=
  mirror_set a.external.nz fun _ hx => a.external.mirror_head a.axis_root hx

theorem mirror_rim (a : Short h r) (D : Finset ℂ) :
    (rim h r D).image (mirror (pole h r)) = rim h r (D.image (mirror (pole h r))) := by
  let p := pole h r
  have hr : (roots h).image (mirror p) = roots h :=
    mirror_set a.external.nz fun _ hx => a.external.mirror_mem a.axis_root hx
  have he : ((heads h p \ D).image (partner p)).image (mirror p) =
      ((heads h p \ D).image (mirror p)).image (partner p) := by
    rw [image_image,image_image]
    exact image_congr (fun _ hx => (a.external.exchange (mem_sdiff.mp hx).1).symm)
  rw [rim,rim,keep,keep,image_sdiff _ _ (mirror_map a.external.nz),hr,dropped,dropped,
    image_union,he,image_sdiff _ _ (mirror_map a.external.nz),head_image a]

theorem Form.equiv (f : Form h r D) (g : Form h r E) :
    affineClass (figure h r D) = affineClass (figure h r E) ↔
      D = E ∨ D.image (mirror (pole h r)) = E := by
  constructor
  · intro he
    obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
    obtain ⟨a,hp,ha⟩ := f.maps g hF
    rcases pole_isometry a f.external.nz hp with h1|h1
    · left
      have hi : (rim h r D).image F = (rim h r D).image id := image_congr (fun x _ => h1 x)
      rw [hi,image_id] at ha
      rw [←f.marker,←g.marker,ha]
    right
    have hi : (rim h r D).image F = (rim h r D).image (mirror (pole h r)) :=
      image_congr (fun x _ => h1 x)
    rw [←f.marker,←g.marker,image_sdiff _ _ (mirror_map f.external.nz),head_image f.toShort,
      ←hi,ha]
  rintro (rfl|rfl)
  · rfl
  let p := pole h r
  have he : (figure h r D).image (reflection (code p)) = (figure h r D).image (mirror p) :=
    image_congr (fun _ _ => reflection_apply (unit_ne (roots_unit f.pos f.axis_root)) _)
  refine affineClass_eq_iff.mpr ⟨reflection (code p),?_⟩
  rw [he,figure,figure,image_insert,mirror_pole f.external.nz,mirror_rim f.toShort]

end Solo

end Directions
