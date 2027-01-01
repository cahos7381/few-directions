/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenGrid
public import Odd31.Even.EvenPolygon
public import Odd31.Even.EvenCount

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace FamilyKey

/-- One explicit point in each affine automorphism orbit. -/
def marks : FamilyKey → Finset ℂ
  | pencil A _ _ _ => insert 0 (arm A ∪ shaft {1})
  | cross q m n _ _ _ => crossMarks q m n
  | rows r m n _ _ =>
    if r=3 ∧ m=1 ∧ n=0 then insert 0 (row 2) else shortRowMarks r m n
  | polygon _ _ => {0,1}

def markCount : FamilyKey → ℕ
  | pencil A _ _ _ => A.card+2
  | cross _ m n _ _ _ => if m=n then m+1 else m+n+1
  | rows r m n _ _ => if r=3 ∧ m=1 ∧ n=0 then 3 else m+n+(r+1)/2+1
  | polygon _ _ => 2

theorem marks_valid (k : FamilyKey) : MarkList k.model k.marks := by
  cases k with
  | pencil A h₁ hmin hm => exact pencil_marks ⟨h₁,hmin⟩ hm
  | cross q m n hq hm hn => exact cross_marks hq (by omega) (by omega)
  | polygon s hs => exact polygon_marks hs
  | rows r m n hr hb =>
    rw [marks]
    split
    · rename_i he
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact grid_marks
    exact short_row_marks hr hb (by assumption)

theorem orbits (k : FamilyKey) : orbitCount k.model = k.markCount := by
  cases k with
  | pencil A h₁ hmin hm => exact pencil_orbits ⟨h₁,hmin⟩ hm
  | cross q m n hq hm hn => exact cross_orbits hq (by omega : 0<m) (by omega : 0<n)
  | polygon s hs => exact polygon_orbits hs
  | rows r m n hr hb =>
    rw [markCount]
    split
    · rename_i he
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact grid_orbits
    exact short_row_count hr hb (by assumption)

theorem marks_card (k : FamilyKey) : k.marks.card=k.markCount :=
  k.marks_valid.count.symm.trans k.orbits

theorem mark_unique (k : FamilyKey) (hx : x ∈ k.model) :
    ∃! y, y∈k.marks ∧ pointOrbit k.model x=pointOrbit k.model y := by
  obtain ⟨y,hy,he⟩ := k.marks_valid.cover _ hx
  exact ⟨y,⟨hy,he⟩,fun _ hz => k.marks_valid.inj hz.1 hy (hz.2.symm.trans he)⟩

end FamilyKey

/-- A reduced infinite-family model with one orbit representative marked. -/
structure PunctureKey where
  key : FamilyKey
  mark : ℂ
  mem : mark ∈ key.marks

/-- A completion in one of the four classical families. The deleted point
is allowed to be any point, including the centre. -/
def PuncturedFamily (P : Finset ℂ) : Prop :=
  ∃ a : ℂ, a ∉ P ∧ FourFamilies (insert a P)

namespace PunctureKey

def model (k : PunctureKey) := k.key.model.erase k.mark

def Realizes (k : PunctureKey) (P : Finset ℂ) := ∃ F : PlaneMap, P.image F=k.model

theorem in_model (k : PunctureKey) : k.mark ∈ k.key.model :=
  k.key.marks_valid.sub k.mem

theorem model_valid (k : PunctureKey) : PuncturedFamily k.model :=
  ⟨k.mark,notMem_erase _ _,by rw [model,insert_erase k.in_model];exact k.key.realizes_self.four⟩

theorem realizes_self (k : PunctureKey) : k.Realizes k.model :=
  ⟨AffineEquiv.refl ℝ ℂ,image_id⟩

theorem Realizes.valid {k : PunctureKey} (h : k.Realizes P) : PuncturedFamily P := by
  obtain ⟨F,hF⟩ := h
  refine ⟨F.symm k.mark,?_,?_⟩
  · intro hx
    have hh := mem_image_of_mem F hx
    rw [hF,F.apply_symm_apply] at hh
    exact notMem_erase _ _ hh
  apply FourFamilies.pull F
  rw [image_insert,F.apply_symm_apply,hF,model,insert_erase k.in_model]
  exact k.key.realizes_self.four

theorem model_equiv_iff (k l : PunctureKey) :
    (∃ F : PlaneMap, k.model.image F=l.model) ↔ k=l := by
  refine ⟨?_,fun he => he ▸ k.realizes_self⟩
  obtain ⟨k,x,hx⟩ := k
  obtain ⟨l,y,hy⟩ := l
  rintro ⟨F,hF⟩
  obtain ⟨he,hz⟩ := (erase_image_iff k.model_critical l.model_critical
    (k.marks_valid.sub hx) (l.marks_valid.sub hy) F).mp hF
  have hk := (FamilyKey.model_equiv_iff k l).mp ⟨F,he⟩
  subst l
  have hh : x=y := k.marks_valid.inj hx hy (pointOrbit_eq.mpr ⟨F,he,hz⟩)
  clear hz
  subst y
  rfl

theorem Realizes.unique {k l : PunctureKey} (h : k.Realizes P) (g : l.Realizes P) : k=l := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨G,hG⟩ := g
  apply (model_equiv_iff _ _).mp
  refine ⟨F.symm.trans G,?_⟩
  change k.model.image (G ∘ F.symm) = _
  rw [←image_image,←hF,image_affine_symm,hG]

end PunctureKey

theorem punctured_family_iff_unique :
    PuncturedFamily P ↔ ∃! k : PunctureKey, k.Realizes P := by
  refine ⟨?_,fun h => h.exists.elim (fun _ hk => hk.valid)⟩
  rintro ⟨a,ha,hf⟩
  obtain ⟨k,F,hF⟩ := FamilyKey.of_four hf
  have hx : F a ∈ k.model := hF ▸ mem_image_of_mem F (mem_insert_self a P)
  obtain ⟨y,hy,he⟩ := k.marks_valid.cover _ hx
  obtain ⟨G,hG,hx'⟩ := pointOrbit_eq.mp he
  let l : PunctureKey := ⟨k,y,hy⟩
  have hh : l.Realizes P := by
    refine ⟨F.trans G,?_⟩
    have hh' := (erase_image_iff hf.critical k.model_critical (mem_insert_self a P)
      (k.marks_valid.sub hy) (F.trans G)).mpr
      ⟨by change (insert a P).image (G ∘ F) = _;rw [←image_image,hF,hG],hx'⟩
    rw [erase_insert ha] at hh'
    exact hh'
  exact ⟨l,hh,fun _ hu => hu.unique hh⟩

end Directions.Critical
