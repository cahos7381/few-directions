/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenUniqueness
public import Critical31.CentralSymmetry

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

/-- An even noncollinear set meeting the sharp even direction bound. -/
structure EvenCritical (P : Finset ℂ) : Prop where
  noncol : ¬Collinear ℝ (P : Set ℂ)
  even : Even P.card
  count : (lines P).card ≤ P.card

/-- A new point giving an odd critical extension. -/
def Completion (P : Finset ℂ) (a : ℂ) : Prop := a ∉ P ∧ Critical (insert a P)

theorem EvenCritical.exact_count (h : EvenCritical P) : (lines P).card = P.card := by
  have hu := jamison_ungar h.noncol
  have hb := h.count
  obtain ⟨k,hk⟩ := h.even
  omega

theorem EvenCritical.image (h : EvenCritical P) (F : PlaneMap) : EvenCritical (P.image F) := by
  refine ⟨?_,by rw [card_image_of_injective _ F.injective];exact h.even,?_⟩
  · intro hh
    apply h.noncol
    obtain ⟨p,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hh
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨F.symm p,F.symm.linear v,?_⟩
    intro x hx
    obtain ⟨t,he⟩ := hv (F x) (mem_image_of_mem F hx)
    have ht := congrArg F.symm he
    rw [F.symm_apply_apply,F.symm.map_vadd,map_smul] at ht
    exact ⟨_,ht⟩
  rw [card_image_of_injective _ F.injective,card_lines_affine]
  exact h.count

theorem EvenCritical.nonempty (h : EvenCritical P) : P.Nonempty := by
  rcases P.eq_empty_or_nonempty with rfl|hp
  · exact (h.noncol (by rw [coe_empty];exact collinear_empty ℝ ℂ)).elim
  exact hp

private theorem partner_collinear (h : Balanced P o) (hx : x ∈ P.erase o) :
    ∃ y ∈ P.erase o, y ≠ x ∧ Collinear ℝ ({o,x,y} : Set ℂ) := by
  obtain ⟨y,hy,he,r,hr,hh⟩ := h.partner hx
  refine ⟨y,hy,he,?_⟩
  rw [collinear_iff_code (mem_erase.mp hx).1.symm (mem_erase.mp hy).1.symm,hh,code_smul _ hr.ne]

/-- Every point belongs to a collinear triple passing through the centrex.
Deleting any one point therefore preserves noncollinearity. -/
theorem erase_noncollinear (h : Critical P) (ha : a ∈ P) :
    ¬Collinear ℝ (↑(P.erase a) : Set ℂ) := by
  obtain ⟨o,ho,_⟩ := h.center
  intro hc
  apply h.noncol
  have hh : (P : Set ℂ) = insert a (↑(P.erase a) : Set ℂ) := by
    rw [←coe_insert,insert_erase ha]
  rw [hh]
  by_cases he : a=o
  · subst o
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (P.erase a).card by
      have := h.five_le
      have := card_erase_add_one ha
      omega)
    obtain ⟨y,hy,he,hc'⟩ := partner_collinear ho hx
    exact (hc.collinear_insert_iff_of_ne hx hy he.symm).mpr hc'
  obtain ⟨y,hy,he',hc'⟩ := partner_collinear ho (mem_erase.mpr ⟨he,ha⟩)
  have h₁ := mem_erase.mpr ⟨Ne.symm he,ho.mem⟩
  have h₂ := mem_erase.mpr ⟨he',(mem_erase.mp hy).2⟩
  rw [Set.insert_comm] at hc'
  exact (hc.collinear_insert_iff_of_ne h₁ h₂ (mem_erase.mp hy).1.symm).mpr hc'

theorem erase_even (h : Critical P) (ha : a ∈ P) : EvenCritical (P.erase a) := by
  have hc := card_erase_add_one ha
  refine ⟨h.erase_noncollinear ha,?_,?_⟩
  · obtain ⟨k,hk⟩ := h.odd
    exact ⟨k,by omega⟩
  have hu := card_le_card (codes_mono (erase_subset a P))
  rw [←card_lines,←card_lines] at hu
  have := h.count_add_one
  omega

theorem erase_codes (h : Critical P) (ha : a ∈ P) : codes (P.erase a) = codes P := by
  apply eq_of_subset_of_card_le (codes_mono (erase_subset a P))
  rw [←card_lines,←card_lines,(h.erase_even ha).exact_count,h.exact_count,card_erase_of_mem ha]

theorem Completion.even (h : Completion P a) : EvenCritical P := by
  simpa only [erase_insert h.1] using h.2.erase_even (mem_insert_self a P)

theorem Completion.codes_eq (h : Completion P a) : codes (insert a P) = codes P := by
  simpa only [erase_insert h.1] using (h.2.erase_codes (mem_insert_self a P)).symm

theorem Completion.image (h : Completion P a) (F : PlaneMap) : Completion (P.image F) (F a) := by
  constructor
  · rw [mem_image]
    simpa [F.injective.eq_iff] using h.1
  rw [←image_insert]
  exact h.2.affine_critical F

theorem completion_unique (hn : 14 ≤ P.card) (ha : Completion P a) (hb : Completion P b) :
    a=b := by
  obtain ⟨o,_,ho⟩ := ha.2.central_symmetry (by rw [card_insert_of_notMem ha.1];omega)
  obtain ⟨u,_,hu⟩ := hb.2.central_symmetry (by rw [card_insert_of_notMem hb.1];omega)
  exact symmetric_completion_unique ha.even.noncol ha.1 hb.1 ha.2.odd ho hu

end Directions.Critical
