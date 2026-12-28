module

public import Directions.NearMinimum.PoleIso
public import Directions.NearMinimum.PhaseRigid

/-!
# An affine map after deleting a vertex remembers both poles

The midpoint of the regular polygon is fixed, and the only
non-unit points are the two poles. Their images determine the
orthogonal map up to reflection in the polar axis.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Twin

open Symmetry

variable {P Q : Finset ℂ} {F : PlaneMap} {p q x y : ℂ} {h d : ℕ}

def deletion (h : ℕ) (p x : ℂ) := affineClass ((config h p).erase x)

def mirror (p x : ℂ) := code p * conj x

def orbit (p x : ℂ) : Finset ℂ := {x,-x,mirror p x,-mirror p x}

theorem mem_orbit : y ∈ orbit p x ↔
    y = x ∨ y = -x ∨ y = mirror p x ∨ y = -mirror p x := by
  simp only [orbit,mem_insert,mem_singleton]

theorem Valid.shape (v : Valid h p) :
    ∀ z ∈ config h p, z = p ∨ z = -p ∨ ‖z‖ = 1 := by
  intro z hz
  rcases mem.mp hz with e|e|e
  · exact Or.inr (Or.inl e)
  · exact Or.inl e
  exact Or.inr (Or.inr (roots_unit v.pos e))

theorem erase_sub (h : ℕ) (p x : ℂ) : (roots h).erase x ⊆ (config h p).erase x :=
  erase_subset_erase _ sub

theorem Valid.kept (v : Valid h p) (hx : x ∈ roots h) :
    p ∈ (config h p).erase x ∧ -p ∈ (config h p).erase x := by
  exact ⟨mem_erase.mpr ⟨fun h => v.not_mem (h.symm ▸ hx),pos_mem⟩,
    mem_erase.mpr ⟨fun h => v.neg_not_mem (mem_insert_of_mem (h.symm ▸ hx)),neg_mem⟩⟩

theorem Valid.isometry (v : Valid h p) (hh : 8 ≤ h)
    (hq : ∀ z ∈ Q, z = q ∨ z = -q ∨ ‖z‖ = 1)
    (he : ((config h p).erase x).image F = Q) : PoleIso F := by
  have hc := pred_card_le_card_erase (s := roots h) (a := x)
  rw [card_roots v.pos] at hc
  exact pole_iso (erase_sub ..) (by omega)
    (fun _ hz => roots_unit v.pos (mem_erase.mp hz).2) hq he

theorem Valid.not_solo (v : Valid h p) (hh : 8 ≤ h) (hx : x ∈ roots h) (hd : 0 < d) :
    deletion h p x ≠ affineClass (Solo.config d q) := by
  intro he
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  have a := v.isometry hh (solo_shape hd q) hF
  have hf (z) (hz : z ∈ (config h p).erase x) (hn : ‖z‖ ≠ 1) : F z = q := by
    have ht := mem_image_of_mem F hz
    rw [hF,Solo.config,mem_insert] at ht
    exact ht.resolve_right (fun h => hn ((a.norm z).symm.trans (roots_unit hd h)))
  have h1 := hf p (v.kept hx).1 v.off
  have h2 := hf (-p) (v.kept hx).2 (by rw [norm_neg];exact v.off)
  exact v.nz (neg_eq_self.mp (F.injective (h2.trans h1.symm)))

theorem mirror_pole (hp : p ≠ 0) : mirror p p = p :=
  div_mul_cancel₀ _ (show conj p ≠ 0 by simpa using hp)

theorem Valid.mirror_root (v : Valid h p) (hx : x ∈ roots h) : mirror p x ∈ roots h :=
  mul_mem_roots v.pos v.axis (Phase.conj_root v.pos hx)

theorem Valid.orbit_sub (v : Valid h p) (hx : x ∈ roots h) : orbit p x ⊆ roots h := by
  intro y hy
  rcases mem_orbit.mp hy with rfl|rfl|rfl|rfl
  · exact hx
  · exact v.neg hx
  · exact v.mirror_root hx
  exact v.neg (v.mirror_root hx)

theorem image_orbit (a : PoleIso F) (hp : p ≠ 0) (he : F p = p ∨ F p = -p) (x : ℂ) :
    F x ∈ orbit p x := by
  have hne : F 1 ≠ 0 := a.zero ▸ F.injective.ne one_ne_zero
  rw [mem_orbit]
  rcases a.form with e|e
  · rw [e] at he
    simp only [rotation_apply hne] at he
    rw [e,rotation_apply hne]
    rcases he with h|h
    · rw [mul_right_cancel₀ hp (h.trans (one_mul _).symm),one_mul];simp
    rw [mul_right_cancel₀ hp (h.trans (show -p = (-1)*p by simp)),neg_one_mul];simp
  rw [e] at he
  simp only [reflection_apply hne] at he
  rw [e,reflection_apply hne]
  have hc : conj p ≠ 0 := by simpa using hp
  rcases he with h|h
  · exact Or.inr (Or.inr (Or.inl (by rw [(eq_div_iff hc).mpr h];rfl)))
  exact Or.inr (Or.inr (Or.inr (by rw [(eq_div_iff hc).mpr h,neg_div,neg_mul];rfl)))


theorem image_fix {A : Finset ℂ} (F : PlaneMap) (hf : ∀ z ∈ A, F z ∈ A) :
    A.image F = A :=
  eq_of_subset_of_card_le (image_subset_iff.mpr hf)
    (card_image_of_injective A F.injective).ge

theorem Valid.polar_deletion (v : Valid h p) (hh : 8 ≤ h) (hx : x ∈ roots h)
    (he : deletion h p x = deletion h p y) : y ∈ orbit p x := by
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  have a := v.isometry hh (q := p) (fun z hz => v.shape z (mem_erase.mp hz).2) hF
  have hq := mem_image_of_mem F (v.kept hx).1
  rw [hF] at hq
  have h1 := v.shape _ (mem_erase.mp hq).2
  rw [a.norm] at h1
  have hpol : F p = p ∨ F p = -p := h1.imp_right (fun h => h.resolve_right v.off)
  have hall : (config h p).image F = config h p := by
    apply image_fix
    intro z hz
    rcases mem.mp hz with rfl|rfl|hz
    · rw [a.neg]; rcases hpol with e|e
      · rw [e];exact neg_mem
      rw [e,neg_neg];exact pos_mem
    · rcases hpol with e|e
      · rw [e];exact pos_mem
      rw [e];exact neg_mem
    exact sub (v.orbit_sub hz (image_orbit a v.nz hpol _))
  have heq : F x = y := by
    rw [image_erase F.injective,hall] at hF
    by_contra hn
    have hm : F x ∈ (config h p).erase y :=
      mem_erase.mpr ⟨hn,by rw [←hall];exact mem_image_of_mem F (sub hx)⟩
    rw [←hF] at hm
    exact notMem_erase _ _ hm
  rw [←heq]
  exact image_orbit a v.nz hpol _

theorem same_deletion (F : PlaneMap) (he : (config h p).image F = config h p)
    (x : ℂ) : deletion h p x = deletion h p (F x) :=
  affineClass_eq_iff.mpr ⟨F,by rw [image_erase F.injective,he]⟩

theorem Valid.flip (v : Valid h p) (x : ℂ) : deletion h p x = deletion h p (-x) := by
  let F := multiplyBy (-1) (by norm_num)
  have hf : ∀ z, F z = -z := fun z => by simp [F]
  have hF : (config h p).image F = config h p := by
    apply image_fix
    intro z hz
    rw [hf]
    rcases mem.mp hz with rfl|rfl|hz
    · rw [neg_neg];exact pos_mem
    · exact neg_mem
    exact sub (v.neg hz)
  simpa only [hf] using same_deletion F hF x

theorem Valid.reflect (v : Valid h p) (x : ℂ) :
    deletion h p x = deletion h p (mirror p x) := by
  let F := reflection (code p)
  have hf : ∀ z, F z = mirror p z :=
    reflection_apply (unit_ne (roots_unit v.pos v.axis))
  have hF : (config h p).image F = config h p := by
    apply image_fix
    intro z hz
    rw [hf]
    rcases mem.mp hz with rfl|rfl|hz
    · rw [show mirror p (-p) = -mirror p p by simp [mirror],mirror_pole v.nz];exact neg_mem
    · rw [mirror_pole v.nz];exact pos_mem
    exact sub (v.mirror_root hz)
  simpa only [hf] using same_deletion F hF x

theorem Valid.deletion_iff (v : Valid h p) (hh : 8 ≤ h) (hx : x ∈ roots h) :
    deletion h p x = deletion h p y ↔ y ∈ orbit p x := by
  refine ⟨v.polar_deletion hh hx,fun hy => ?_⟩
  rcases mem_orbit.mp hy with rfl|rfl|rfl|rfl
  · rfl
  · exact v.flip x
  · exact v.reflect x
  exact (v.reflect x).trans (v.flip _)

end Twin

end Directions
