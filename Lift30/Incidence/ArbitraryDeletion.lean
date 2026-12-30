/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryTag

/-!
# Affine classes obtained by deleting one point of a wheel
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Wheel

open LinearBound Chord
open scoped ComplexConjugate

variable {h : ℕ} {p x y : ℂ}

/-- Affine class of the wheel with one point removed. -/
def deletion (h : ℕ) (p x : ℂ) := affineClass ((points h p).erase x)

def mirror (p x : ℂ) : ℂ := code p * conj x

def orbit (p x : ℂ) : Finset ℂ := {x,-x,mirror p x,-mirror p x}

theorem mem_orbit : y ∈ orbit p x ↔ y=x ∨ y= -x ∨ y=mirror p x ∨ y= -mirror p x := by
  simp only [orbit,mem_insert,mem_singleton]

theorem orbit_iff (hp : p ≠ 0) : folded (y/p) = folded (x/p) ↔ y ∈ orbit p x := by
  have hm : mirror p x / p = conj (x/p) := by
    rw [mirror,code,map_div₀]
    field_simp
  rw [folded_iff,mem_orbit,←hm,← neg_div,← neg_div]
  simp only [div_left_inj₀ hp]

theorem mirror_pole (hp : p ≠ 0) : mirror p p = p :=
  div_mul_cancel₀ _ (by simpa using hp : conj p ≠ 0)

theorem tag_erased (hx : x ∈ points h p) :
    tag ((points h p).erase x) h p = {folded (x/p)} := by
  have hs : points h p \ (points h p).erase x = {x} := by
    rw [← sdiff_singleton_eq_erase,Finset.sdiff_sdiff_eq_self (singleton_subset_iff.mpr hx)]
  rw [tag,hs,image_singleton]

namespace Valid
variable (v : Valid h p)
include v

theorem erase_near (x : ℂ) : Near ((points h p).erase x) h p := by
  refine ⟨v,erase_subset ..,?_⟩
  have h₀ := pred_card_le_card_erase (s:=points h p) (a:=x)
  rw [v.size] at h₀
  omega

theorem deletion_iff (hh : 9 ≤ h) (hx : x ∈ points h p) (hy : y ∈ points h p) :
    deletion h p y = deletion h p x ↔ y ∈ orbit p x := by
  rw [deletion,deletion,(v.erase_near y).class_iff (v.erase_near x) hh,
    and_iff_right rfl,tag_erased hy,tag_erased hx,singleton_inj,orbit_iff v.nz]

theorem orbit_sub (hx : x ∈ roots h) : orbit p x ⊆ roots h := by
  have ht : mirror p x ∈ roots h := mul_mem_roots v.pos v.axis (Phase.conj_root v.pos hx)
  intro y hy
  rcases mem_orbit.mp hy with rfl|rfl|rfl|rfl
  · exact hx
  · exact Moving.neg_root v.pos v.even hx
  · exact ht
  exact Moving.neg_root v.pos v.even ht

theorem fibre (hh : 9 ≤ h) (hx : x ∈ roots h) :
    (roots h).filter (fun y => deletion h p y = deletion h p x) = orbit p x := by
  have hs : roots h ⊆ points h p := fun _ he => mem.mpr (Or.inr (Or.inr (Or.inr he)))
  ext y
  rw [mem_filter]
  exact ⟨fun h => (v.deletion_iff hh (hs hx) (hs h.1)).mp h.2,
    fun h => ⟨v.orbit_sub hx h,(v.deletion_iff hh (hs hx) (hs (v.orbit_sub hx h))).mpr h⟩⟩

theorem antipoles (hh : 9 ≤ h) : deletion h p (-p) = deletion h p p := by
  have ha : p ∈ points h p := mem.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hb : -p ∈ points h p := mem.mpr (Or.inr (Or.inl rfl))
  exact (v.deletion_iff hh ha hb).mpr (mem_orbit.mpr (Or.inr (Or.inl rfl)))

theorem other_deletions (hh : 9 ≤ h) :
    ((points h p).image (deletion h p)).card =
      ((roots h).image (deletion h p)).card+2 := by
  have hs : roots h ⊆ points h p := fun _ he => mem.mpr (Or.inr (Or.inr (Or.inr he)))
  have h0 : 0 ∈ points h p := mem.mpr (Or.inl rfl)
  have hp : p ∈ points h p := mem.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have h₁ : deletion h p 0 ≠ deletion h p p := by
    rw [ne_eq,v.deletion_iff hh hp h0,mem_orbit,mirror_pole v.nz]
    simp [Ne.symm v.nz,v.nz]
  have h₂ : deletion h p p ∉ (roots h).image (deletion h p) := by
    intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    have ht := (v.deletion_iff hh hp (hs hx)).mp he
    rw [mem_orbit,mirror_pole v.nz] at ht
    have hu := v.unit _ hx
    rcases ht with rfl|rfl|rfl|rfl <;> simp [v.off] at hu
  have h₃ : deletion h p 0 ∉ (roots h).image (deletion h p) := by
    intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    have ht := (v.deletion_iff hh h0 (hs hx)).mp he
    simp [mem_orbit,mirror] at ht
    exact unit_ne (v.unit _ hx) ht
  rw [points,Trim.figure,image_insert,image_insert,image_insert,v.antipoles hh,
    insert_idem,card_insert_of_notMem (by simp [h₁,h₃]),card_insert_of_notMem h₂]

theorem axial_deletions (hh : 9 ≤ h) (hx : x ∈ roots h) :
    ((axisFive p x).image (deletion h p)).card = 3 := by
  have h0 : 0 ∈ points h p := mem.mpr (Or.inl rfl)
  have hp : p ∈ points h p := mem.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hx' : x ∈ points h p := mem.mpr (Or.inr (Or.inr (Or.inr hx)))
  have hn : -x ∈ points h p := mem.mpr (Or.inr (Or.inr
    (Or.inr (Moving.neg_root v.pos v.even hx))))
  have ht : deletion h p (-x) = deletion h p x :=
    (v.deletion_iff hh hx' hn).mpr (mem_orbit.mpr (Or.inr (Or.inl rfl)))
  have h₁ : deletion h p 0 ≠ deletion h p p := by
    rw [ne_eq,v.deletion_iff hh hp h0,mem_orbit,mirror_pole v.nz]
    simp [Ne.symm v.nz,v.nz]
  have h₂ : deletion h p 0 ≠ deletion h p x := by
    rw [ne_comm,ne_eq,v.deletion_iff hh h0 hx']
    simp [mem_orbit,mirror,unit_ne (v.unit _ hx)]
  have h₃ : deletion h p p ≠ deletion h p x := by
    rw [ne_comm,ne_eq,v.deletion_iff hh hp hx',mem_orbit,mirror_pole v.nz]
    intro h
    have hu := v.unit _ hx
    rcases h with rfl|rfl|rfl|rfl <;> simp [v.off] at hu
  simp [axisFive,Trim.figure,v.antipoles hh,ht,h₁,h₂,h₃]

end Valid


end Wheel

end Directions.BandGap.Lift

