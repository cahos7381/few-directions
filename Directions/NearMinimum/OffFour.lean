module

public import Directions.NearMinimum.ApexRigid

/-!
# Exactly two noncentred classes for even n at 2n−4

The polygons have orders n−1 and n. The construction is valid already
for every even size at least ten. The reverse implication uses the
large threshold in the reduction to conics.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {P Q : Finset ℂ} {z p : ℂ} {n j : ℕ}

def AtApex (P : Finset ℂ) (z : ℂ) (j : ℕ) : Prop :=
  ∃ F : PlaneMap, F z = 1 ∧ P.image F = Apex.config j

theorem AtApex.valid (h : AtApex P z j) (hj : 8 < j) :
    General P ∧ SingleInterior P z ∧ ¬CentredEllipse P z ∧
      (lines P).card+4 = 2*P.card := by
  obtain ⟨F,hF,hs⟩ := h
  have hg := Apex.general hj
  have hi := Apex.single hj
  have hn := Apex.not_centred hj
  have hm := Apex.count hj
  rw [← hs] at hg hi hn hm
  rw [card_lines_affine,card_image_of_injective _ F.injective] at hm
  exact ⟨by simpa using hg.image_affine F.symm,SingleInterior.of_affine F (by rwa [hF]),
    fun he => hn (by rw [← hF]; exact he.image F),hm⟩

theorem AtApex.class_eq (h : AtApex P z j) : affineClass P = affineClass (Apex.config j) := by
  obtain ⟨F,_,hs⟩ := h
  rw [← hs,affineClass_image]

theorem off_four (hn : 60000 ≤ P.card) (hg : General P)
    (hi : SingleInterior P z) (hm : (lines P).card+4 ≤ 2*P.card) (hc : ¬CentredEllipse P z) :
    Even P.card ∧ (AtApex P z P.card ∨ AtApex P z (P.card-1)) := by
  obtain ⟨F,p,j,ho⟩ := (four_reduction hn hg hi hm).resolve_left hc
  have hG := hg.image_affine F
  have hI := hi.image_affine F
  obtain ⟨hJ,hQ,hS⟩ := ho.saturated hG hI
    (by rw [card_image_of_injective _ F.injective]; omega)
    (by rwa [card_lines_affine,card_image_of_injective _ F.injective])
  rw [hQ] at hG hI
  obtain ⟨G,hg',he⟩ := Apex.forced hS hG hI hJ
  have hs : P.image (F.trans G) = Apex.config j := by
    rw [show P.image (F.trans G) = (P.image F).image G by rw [image_image]; rfl,hQ,he]
  have he' : AtApex P z j := ⟨F.trans G,hg',hs⟩
  have hsize := congrArg Finset.card hs
  rw [card_image_of_injective _ (F.trans G).injective,Apex.size (by omega)] at hsize
  by_cases hj : Even j
  · rw [ite_eq_left hj] at hsize
    exact ⟨by rwa [hsize],Or.inl (by rwa [hsize])⟩
  rw [ite_eq_right hj] at hsize
  exact ⟨by rw [hsize]; exact Nat.even_add_one.mpr hj,Or.inr (by rwa [hsize,Nat.add_sub_cancel])⟩

theorem off_four_iff (hn : 60000 ≤ P.card) :
    (General P ∧ SingleInterior P z ∧ ¬CentredEllipse P z ∧ (lines P).card+4 = 2*P.card) ↔
    Even P.card ∧ (AtApex P z P.card ∨ AtApex P z (P.card-1)) := by
  constructor
  · rintro ⟨hg,hi,hc,hm⟩
    exact off_four hn hg hi hm.le hc
  rintro ⟨_,h|h⟩ <;> exact h.valid (by omega)

/-- Classes at the specified count for which the interior point cannot
be the centre of an ellipse through the other points. -/
def offClasses (n : ℕ) : Set (Set (Finset ℂ)) :=
  {C | ∃ (P : Finset ℂ) (z : ℂ), P.card = n ∧ General P ∧ SingleInterior P z ∧
    ¬CentredEllipse P z ∧ (lines P).card+4 = 2*n ∧ affineClass P = C}

theorem apex_members (hn : 10 ≤ n) (he : Even n) :
    affineClass (Apex.config n) ∈ offClasses n ∧
    affineClass (Apex.config (n-1)) ∈ offClasses n ∧
    affineClass (Apex.config n) ≠ affineClass (Apex.config (n-1)) := by
  have ho : Odd (n-1) := by rw [Nat.even_iff] at he;rw [Nat.odd_iff];omega
  have h (j : ℕ) (hj : 8 < j) (hs : (Apex.config j).card = n) :
      affineClass (Apex.config j) ∈ offClasses n :=
    ⟨_,1,hs,Apex.general hj,Apex.single hj,Apex.not_centred hj,by rw [Apex.count hj,hs],rfl⟩
  exact ⟨h _ (by omega) (by rw [Apex.size (by omega),ite_eq_left he]),
    h _ (by omega) (by
      rw [Apex.size (by omega),ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
      omega),Apex.different (by omega) (by omega) he ho⟩

theorem off_classes_eq (hn : 60000 ≤ n) (he : Even n) :
    offClasses n = {affineClass (Apex.config n),affineClass (Apex.config (n-1))} := by
  obtain ⟨ha,hb,_⟩ := apex_members (by omega) he
  ext C
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨P,z,rfl,hg,hi,hc,hm,rfl⟩
    exact (off_four hn hg hi hm.le hc).2.imp AtApex.class_eq AtApex.class_eq
  rintro (rfl|rfl) <;> assumption

theorem off_four_count (hn : 60000 ≤ n) :
    (offClasses n).Finite ∧ (offClasses n).ncard = if Even n then 2 else 0 := by
  by_cases he : Even n
  · have hne := (apex_members (by omega) he).2.2
    rw [off_classes_eq hn he,ite_eq_left he,Set.ncard_pair hne]
    simp
  have hem : offClasses n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨P,p,rfl,hg,hi,hc,hm,_⟩
    exact he (off_four hn hg hi hm.le hc).1
  rw [hem,ite_eq_right he]
  simp

end Directions
