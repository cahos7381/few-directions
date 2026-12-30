/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuFill

/-!
# Rigidity of all projectivities after deleting a single point
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

theorem Extremal.monomial_image (hw : IsPrimitiveRoot w 60)
    (ha : Extremal A) (hf : F.Proper) (hm : ¬ F.Mixed) :
    ∃ (i : Fin 5) (s : ℂ), ∀ x ∈ A, ∃ y ∈ (model w i).image (s*·), F.Holds x y := by
  obtain ⟨i,t,⟨h,hh,ht⟩,rfl⟩ := (extremal_iff hw).mp ha
  have hn := unit_ne (roots_unit hh ((mem_roots hh).mpr ht))
  unfold Form.Mixed at hm
  push Not at hm
  by_cases hd : F.a ≠ 0 ∨ F.d ≠ 0
  · obtain ⟨hb,hc⟩ := hm hd
    have h : F.a*F.d ≠ 0 := by simpa [Form.Proper,hb] using hf
    have ha' := left_ne_zero_of_mul h
    refine ⟨i,F.d/(F.a*t),?_⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hn' := unit_ne (roots_unit (by decide) (model_roots hw i hx))
    refine ⟨_,mem_image_of_mem _ (model_inv hw hx),?_⟩
    rw [Form.Holds,hb,hc,add_zero,zero_mul,zero_add]
    field_simp
  push Not at hd
  have hb := hf.top.resolve_left (not_not.mpr hd.1)
  refine ⟨i,F.c*t/F.b,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  refine ⟨_,mem_image_of_mem _ hx,?_⟩
  rw [Form.Holds,hd.1,hd.2,zero_mul,zero_add,add_zero]
  field_simp

/-- Every projectivity of two punctured extremal configurations extends
to the full sets and maps the removed points to each other. -/
theorem Carries.lift (ha : Extremal A) (hb : Extremal B)
    (hu : u ∈ A) (hv : v ∈ B) (hc : Carries F (A.erase u) (B.erase v)) :
    Carries F A B ∧ F.Holds u v := by
  suffices H : Carries F A B from ⟨H,hc.missing H hu⟩
  by_cases hm : F.Mixed
  · exact hc.lift_mixed ha hb hu hv hm
  have hw := Apex.edge_root (show 0 < 60 by decide)
  obtain ⟨i,s,hs⟩ := ha.monomial_image hw hc.proper hm
  obtain ⟨j,t,⟨k,hk,ht⟩,hb'⟩ := (extremal_iff hw).mp hb
  have hh : B.erase v ⊆ (model (Apex.edge 60) i).image (s*·) := by
    intro y hy
    obtain ⟨x,hx,he⟩ := hc.reverse.into _ hy
    obtain ⟨z,hz,ez⟩ := hs x (mem_erase.mp hx).2
    rwa [hc.proper.unique (swap_iff.mp he) ez]
  have ht' := unit_ne (roots_unit hk ((mem_roots hk).mpr ht))
  have hc' : 10 ≤ (B.erase v).card := by
    rw [card_erase_of_mem hv,hb.1]; decide
  obtain ⟨rfl,rfl⟩ := shared_roots (i := i) (j := j) hw ht' hh
    (by rw [hb']; exact erase_subset ..) hc'
  rw [hb'] at hs
  exact ⟨hc.proper,ha.1.trans hb.1.symm,hs⟩

def relates (A : Finset ℂ) (u v : ℂ) : Prop :=
  ∃ f, Action A f ∧ f u = v

theorem erase_projective (ha : Extremal A) (hu : u ∈ A) (hv : v ∈ A) :
    Projective (A.erase u) (A.erase v) ↔ relates A u v := by
  constructor
  · intro h
    obtain ⟨F,hf⟩ := projective_carrier.mp h
    obtain ⟨hf',he⟩ := hf.lift ha ha hu hv
    exact ⟨value F,⟨fun _ hx => (hf'.eval_mem hx).1,F,hf.proper,
      fun _ hx => (hf'.eval_mem hx).2⟩, value_eq hf.proper he⟩
  rintro ⟨f,⟨hc,F,hf,he⟩,rfl⟩
  have h : Carries F A A := ⟨hf,rfl,fun _ hx => ⟨_,hc _ hx,he _ hx⟩⟩
  exact projective_carrier.mpr ⟨F,h.drop hu hv (he _ hu)⟩

theorem erase_index (hw : IsPrimitiveRoot w 60) (hu : u ∈ model w i)
    (hv : v ∈ model w j) (he : Projective ((model w i).erase u) ((model w j).erase v)) :
    i = j := by
  obtain ⟨F,d⟩ := projective_carrier.mp he
  have hs := d.lift (model_extremal hw i) (model_extremal hw j) hu hv
  exact (projective_iff hw).mp (projective_carrier.mpr ⟨F,hs.1⟩)

end Directions.BandGap.Lift.Fu
