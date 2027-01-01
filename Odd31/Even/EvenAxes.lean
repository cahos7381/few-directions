/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenMarks

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace FamilyKey

variable {A B : Finset ℝ} {a b q : ℝ} {i j m n : ℕ}

theorem Match.transfer (h : Match P P F) (ha : 0<a) (he : F (a • x)=b • y) :
    F x=(b/a) • y := by
  rw [h.smul] at he
  apply smul_right_injective ℂ ha.ne'
  dsimp only
  rw [he,smul_smul,mul_div_cancel₀ _ ha.ne']

theorem Match.same_line (h : Match P P F) (hA : Axis P x A)
    (ha : a∈A) (hb : b∈A) (he : F (a • x)=b • x) : a • x=b • x := by
  have hp := hA.pos _ ha
  have hh := h.self_axis hA (h.transfer hp he) ⟨_,ha⟩
  rw [abs_of_pos (div_pos (hA.pos _ hb) hp),(div_eq_one_iff_eq hp.ne')] at hh
  rw [hh]

theorem distinct_axes_marks (hA : Based A) (hB : Based B) (hne : A ≠ B) :
    MarkList (axesModel A B) (insert 0 (arm A ∪ shaft B)) := by
  have hx : Axis (axesModel A B) 1 A := axis_of_model hA.pos (positive_shaft hB.pos)
  have hy := axis_of_axes A hB.pos
  apply mark_doubled (Subset.refl _)
  · exact fun _ hz => ⟨_,hz,rfl⟩
  intro F h x hm y hn he
  rcases mem_union.mp hm with hm|hm <;> rcases mem_union.mp hn with hn|hn
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
    exact h.same_line hx ha hb he
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
    exact (hne (hx.based_unique hy h (h.transfer (hA.pos _ ha) he) hA hB)).elim
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
    exact (hne (hy.based_unique hx h (h.transfer (hB.pos _ ha) he) hB hA).symm).elim
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
  exact h.same_line hy ha hb he

theorem equal_axes_marks (hA : Based A) :
    MarkList (axesModel A A) (insert 0 (arm A)) := by
  have hx : Axis (axesModel A A) 1 A := axis_of_model hA.pos (positive_shaft hA.pos)
  apply mark_doubled (subset_union_left (s₁:=arm A) (s₂:=shaft A))
  · intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact ⟨_,hz,rfl⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    refine ⟨_,mem_image_of_mem _ ha,pointOrbit_eq.mpr ⟨_,swap_axes_model A A,?_⟩⟩
    apply Complex.ext <;> simp
  intro F h x hm y hn he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
  exact h.same_line hx ha hb he

theorem pencil_marks (hA : Based A) (hm : 2 ≤ A.card) :
    MarkList (axesModel A {1}) (insert 0 (arm A ∪ shaft {1})) := by
  apply distinct_axes_marks hA based_unit
  intro he
  rw [he,card_singleton] at hm
  omega

theorem pencil_orbits (hA : Based A) (hm : 2 ≤ A.card) :
    orbitCount (axesModel A {1}) = A.card+2 := by
  rw [(pencil_marks hA hm).count,mark_card hA.pos (positive_shaft based_unit.pos),
    shaft_card,card_singleton]

def crossMarks (q : ℝ) (m n : ℕ) :=
  if m=n then insert 0 (arm (powers q m))
  else insert 0 (arm (powers q m) ∪ shaft (powers q n))

theorem cross_marks (hq : 1<q) (hm : 0<m) (hn : 0<n) :
    MarkList (axesModel (powers q m) (powers q n)) (crossMarks q m n) := by
  rw [crossMarks]
  split
  · rename_i he
    rw [he]
    exact equal_axes_marks (based_powers hq hn)
  rename_i he
  apply distinct_axes_marks (based_powers hq hm) (based_powers hq hn)
  intro hh
  exact he ((powers_card hq m).symm.trans ((congrArg Finset.card hh).trans (powers_card hq n)))

theorem cross_orbits (hq : 1<q) (hm : 0<m) (hn : 0<n) :
    orbitCount (axesModel (powers q m) (powers q n)) =
      if m=n then m+1 else m+n+1 := by
  rw [(cross_marks hq hm hn).count,crossMarks]
  split
  · have he : (0:ℂ) ∉ arm (powers q m) := by
      intro hh
      obtain ⟨a,ha,ha'⟩ := mem_image.mp hh
      exact smul_ne_zero (Pos.powers hq _ _ ha).ne' one_ne_zero ha'
    rw [card_insert_of_notMem he,arm_card,powers_card hq]
  rw [mark_card (Pos.powers hq _) (positive_shaft (Pos.powers hq _)),shaft_card,
    powers_card hq,powers_card hq]

end FamilyKey

end Directions.Critical
