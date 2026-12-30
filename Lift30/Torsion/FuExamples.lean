/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuPhases

/-!
# Fourteen endpoints for each of the five configurations
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

/-- For the two phases we list seven pairs of endpoints. -/
def Covered (p : ℂ) (A : Finset ℂ) : Prop := ∀ x ∈ A, ∃ y ∈ A, Through p x y

theorem through_exchange {x y : ℂ} (he : Through p x y) : Through p y x := by
  rw [Through,mul_comm y x,add_comm y]
  exact he

theorem primary_identity (hw : IsPrimitiveRoot w 60) :
    (primary w)^2 + primary w - 1 = 0 := by
  have hh := phase_half hw
  have hp := cyclo_sixty hw
  unfold primary
  linear_combination (w^6-2)*hh + (w^8-w^6+w^4-w^2+1)*hp

set_option maxHeartbeats 3000000 in
theorem primary_cover (hw : IsPrimitiveRoot w 60) : Covered (primary w) (model w 0) := by
  have hh := phase_half hw
  have hp := cyclo_sixty hw
  have h0 : Through (primary w) (w^0) (w^30) := by
    rw [Through,(primary_real hw).real]
    unfold primary
    linear_combination (-w^18+w^12-1)*hh
  have h1 : Through (primary w) (w^2) (w^38) := by
    rw [Through,(primary_real hw).real]
    unfold primary
    linear_combination (-w^28+w^22-w^8)*hh + (w^12-w^10+w^8-w^6+w^4-w^2)*hp
  have h2 : Through (primary w) (w^4) (w^44) := by
    rw [Through,(primary_real hw).real]
    unfold primary
    linear_combination (-w^36+w^30-w^14+w^6-1)*hh + (-w^2+1)*hp
  have h3 : Through (primary w) (w^6) (w^48) := by
    rw [Through,(primary_real hw).real]
    unfold primary
    linear_combination (-w^42+w^36-w^18+w^12-w^6)*hh
  have h4 : Through (primary w) (w^12) (w^54) := by
    rw [Through,(primary_real hw).real]
    unfold primary
    linear_combination (-w^54+w^48-w^18)*hh
  have h5 : Through (primary w) (w^16) (w^56) := by
    rw [Through,(primary_real hw).real]
    unfold primary
    linear_combination (-w^60+w^54+w^30-w^26-w^24-1)*hh + (w^10+w^4-w^2+1)*hp
  have h6 : Through (primary w) (w^22) (w^58) := by
    rw [Through,(primary_real hw).real]
    unfold primary
    linear_combination (-w^68+w^62+w^38-w^32-w^28-w^8+w^2)*hh + (w^12-w^10+w^8-w^6+w^4-w^2)*hp
  intro x hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  change k ∈ ({0,2,4,6,12,16,22,30,38,44,48,54,56,58} : Finset ℕ) at hk
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,mem_image.mpr ⟨30,by decide,rfl⟩,h0⟩
  · exact ⟨_,mem_image.mpr ⟨38,by decide,rfl⟩,h1⟩
  · exact ⟨_,mem_image.mpr ⟨44,by decide,rfl⟩,h2⟩
  · exact ⟨_,mem_image.mpr ⟨48,by decide,rfl⟩,h3⟩
  · exact ⟨_,mem_image.mpr ⟨54,by decide,rfl⟩,h4⟩
  · exact ⟨_,mem_image.mpr ⟨56,by decide,rfl⟩,h5⟩
  · exact ⟨_,mem_image.mpr ⟨58,by decide,rfl⟩,h6⟩
  · exact ⟨_,mem_image.mpr ⟨0,by decide,rfl⟩,through_exchange h0⟩
  · exact ⟨_,mem_image.mpr ⟨2,by decide,rfl⟩,through_exchange h1⟩
  · exact ⟨_,mem_image.mpr ⟨4,by decide,rfl⟩,through_exchange h2⟩
  · exact ⟨_,mem_image.mpr ⟨6,by decide,rfl⟩,through_exchange h3⟩
  · exact ⟨_,mem_image.mpr ⟨12,by decide,rfl⟩,through_exchange h4⟩
  · exact ⟨_,mem_image.mpr ⟨16,by decide,rfl⟩,through_exchange h5⟩
  · exact ⟨_,mem_image.mpr ⟨22,by decide,rfl⟩,through_exchange h6⟩

set_option maxHeartbeats 3000000 in
theorem shifted_cover (hw : IsPrimitiveRoot w 60) : Covered (shifted w) (model w 1) := by
  have hh := phase_half hw
  have hp := cyclo_sixty hw
  have h0 : Through (shifted w) (w^0) (w^30) := by
    rw [Through,(shifted_real hw).real]
    unfold shifted
    linear_combination (-w^19+w^11-1)*hh
  have h1 : Through (shifted w) (w^59) (w^21) := by
    rw [Through,(shifted_real hw).real]
    unfold shifted
    linear_combination (-w^69+w^61+w^39-w^31-w^29-w^9+w)*hh + (w^13-w^11+w^9-w^5+w^3-w)*hp
  have h2 : Through (shifted w) (w^1) (w^39) := by
    rw [Through,(shifted_real hw).real]
    unfold shifted
    linear_combination (-w^29+w^21-w^9)*hh + (w^13-w^11+w^9-w^5+w^3-w)*hp
  have h3 : Through (shifted w) (w^3) (w^49) := by
    rw [Through,(shifted_real hw).real]
    unfold shifted
    linear_combination (-w^41+w^33-w^19+w^11-w^3)*hh
  have h4 : Through (shifted w) (w^5) (w^53) := by
    rw [Through,(shifted_real hw).real]
    unfold shifted
    linear_combination (-w^47+w^39-w^23+w^17-w^9)*hh + (w^7-w^5)*hp
  have h5 : Through (shifted w) (w^7) (w^55) := by
    rw [Through,(shifted_real hw).real]
    unfold shifted
    linear_combination (-w^51+w^43-w^25+w^21-w^13)*hh + (w^9-w^7)*hp
  have h6 : Through (shifted w) (w^11) (w^57) := by
    rw [Through,(shifted_real hw).real]
    unfold shifted
    linear_combination (-w^57+w^49-w^19)*hh
  intro x hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  change k ∈ ({0,1,3,5,7,11,21,30,39,49,53,55,57,59} : Finset ℕ) at hk
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,mem_image.mpr ⟨30,by decide,rfl⟩,h0⟩
  · exact ⟨_,mem_image.mpr ⟨39,by decide,rfl⟩,h2⟩
  · exact ⟨_,mem_image.mpr ⟨49,by decide,rfl⟩,h3⟩
  · exact ⟨_,mem_image.mpr ⟨53,by decide,rfl⟩,h4⟩
  · exact ⟨_,mem_image.mpr ⟨55,by decide,rfl⟩,h5⟩
  · exact ⟨_,mem_image.mpr ⟨57,by decide,rfl⟩,h6⟩
  · exact ⟨_,mem_image.mpr ⟨59,by decide,rfl⟩,through_exchange h1⟩
  · exact ⟨_,mem_image.mpr ⟨0,by decide,rfl⟩,through_exchange h0⟩
  · exact ⟨_,mem_image.mpr ⟨1,by decide,rfl⟩,through_exchange h2⟩
  · exact ⟨_,mem_image.mpr ⟨3,by decide,rfl⟩,through_exchange h3⟩
  · exact ⟨_,mem_image.mpr ⟨5,by decide,rfl⟩,through_exchange h4⟩
  · exact ⟨_,mem_image.mpr ⟨7,by decide,rfl⟩,through_exchange h5⟩
  · exact ⟨_,mem_image.mpr ⟨11,by decide,rfl⟩,through_exchange h6⟩
  · exact ⟨_,mem_image.mpr ⟨21,by decide,rfl⟩,h1⟩

theorem radius_cover (hw : IsPrimitiveRoot w 60) (i : Fin 5) :
    Covered (radius w i) (model w i) := by
  by_cases h : i = 0
  · subst i
    exact primary_cover hw
  rw [radius,ite_eq_right h,phase_model hw h]
  exact shifted_cover (hw.pow_of_coprime _ (phase_coprime i))

theorem Covered.subset (g : Covered p A) (ho : ‖p‖ ≠ 1) (hh : 0 < h)
    (ha : A ⊆ roots h) : A ⊆ ends h p := by
  intro x hx
  obtain ⟨y,hy,he⟩ := g x hx
  rw [ends,mem_filter,he.partner_eq (roots_unit hh (ha hx)) ho]
  exact ⟨ha hx,ha hy⟩

theorem Covered.equal (g : Covered p A) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hh : 0 < h) (ha : A ⊆ roots h) (hc : A.card = 14) : A = ends h p :=
  eq_of_subset_of_card_le (g.subset ho hh ha) (by rw [hc]; exact all_bound hh hp ho)

theorem model_eq (hw : IsPrimitiveRoot w 60) (i : Fin 5) :
    model w i = ends 60 (radius w i) :=
  (radius_cover hw i).equal (radius_real hw i).nz (radius_real hw i).off
    (by decide) (model_roots hw i) (model_card hw i)

def Extremal (A : Finset ℂ) : Prop := A.card = 14 ∧
  ∃ F : Form, F.Proper ∧ F.Mixed ∧ torsion F = (A : Set ℂ)

theorem realization (hh : 0 < h) (ha : A ⊆ roots h) (hc : A.card = 14)
    (hf : F.Proper) (hm : F.Mixed) (he : ∀ x ∈ A, ∃ y ∈ roots h, F.Holds x y) :
    torsion F = (A : Set ℂ) := by
  have ht := torsion_finite hf hm
  have hsub : A ⊆ ht.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset]
    exact dom_subset F hh (mem_filter.mpr ⟨ha hx,he x hx⟩)
  have hle := (fu hf hm).2
  rw [Set.ncard_eq_toFinset_card _ ht] at hle
  have := eq_of_subset_of_card_le hsub (by omega)
  rw [this,Set.Finite.coe_toFinset]

theorem model_extremal (hw : IsPrimitiveRoot w 60) (i : Fin 5) : Extremal (model w i) := by
  have h := radius_real hw i
  have hd := pole_proper h.off
  have hm := pole_mixed h.nz
  refine ⟨model_card hw i,_,hd,hm,realization (by decide) (model_roots hw i)
    (model_card hw i) hd hm ?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := radius_cover hw i x hx
  exact ⟨y,model_roots hw i hy,ray_iff.mpr he⟩

end Directions.BandGap.Lift.Fu
