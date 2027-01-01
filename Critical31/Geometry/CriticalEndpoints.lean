/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalFamilies

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Exact noncollinearity thresholds for powers and half-step rows. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}


theorem needs_two_axes (h : Critical (axesModel A B)) : A.Nonempty ∧ B.Nonempty := by
  constructor
  · by_contra hn
    apply h.noncol
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨0,I,?_⟩
    intro z hz
    change z ∈ axesModel A B at hz
    rcases mem_model.mp hz with rfl|⟨x,hx,_⟩|⟨x,hx,_⟩|he|he
    · exact ⟨0,by simp⟩
    · exact (hn ⟨_,hx⟩).elim
    · exact (hn ⟨_,hx⟩).elim
    · obtain ⟨y,_,rfl⟩ := mem_shaft.mp he
      exact ⟨y,by simp⟩
    obtain ⟨y,_,hy⟩ := mem_shaft.mp he
    exact ⟨-y,by rw [neg_smul,←hy,neg_neg];simp⟩
  by_contra hn
  apply h.noncol
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨0,1,?_⟩
  intro z hz
  change z ∈ axesModel A B at hz
  rcases model_cases hz with ⟨x,_,rfl⟩|he|he
  · exact ⟨x,by simp⟩
  · obtain ⟨y,hy,_⟩ := mem_shaft.mp he
    exact (hn ⟨_,hy⟩).elim
  obtain ⟨y,hy,_⟩ := mem_shaft.mp he
  exact (hn ⟨_,hy⟩).elim

theorem pencil_critical_iff (hA : Pos A) :
    Critical (axesModel A {1}) ↔ A.Nonempty :=
  ⟨fun h => (needs_two_axes h).1,pencil_critical hA⟩

theorem cross_critical_iff (ht : 1 < t) :
    Critical (axesModel (powers t m) (powers t n)) ↔ 0 < m ∧ 0 < n := by
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := needs_two_axes h
    rw [←card_pos,powers_card ht] at ha hb
    exact ⟨ha,hb⟩
  exact fun h => cross_critical ht h.1 h.2

theorem row_critical_iff :
    Critical (rowModel r m n) ↔ 2 ≤ r ∨ r=1 ∧ 0 < m+n := by
  constructor
  · intro h
    rcases le_or_gt 2 r with hr|hr
    · exact Or.inl hr
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · have he : rowModel 0 m n = axesModel (halves m n) ∅ := by
        simp [rowModel,axesModel,row,shaft]
      rw [he] at h
      exact (not_nonempty_empty (needs_two_axes h).2).elim
    rw [one_row_is_axes,pencil_critical_iff (Pos.halves _ _),←card_pos,halves_card] at h
    exact Or.inr ⟨rfl,h⟩
  rintro (hr|⟨rfl,h⟩)
  · exact row_critical hr m n
  exact (one_row_pencil h).critical

theorem swap_axes_model (A B : Finset ℝ) :
    (axesModel A B).image (changeAxes 0 1 1 0 0 0 (by norm_num)) = axesModel B A := by
  let F := changeAxes 0 1 1 0 0 0 (by norm_num)
  have hF : F 0 = 0 := by apply Complex.ext <;> simp [F]
  have ha : (arm A).image F = shaft A := by
    rw [arm,shaft,image_image]
    apply image_congr
    intro x _
    apply Complex.ext <;> simp [F]
  have hb : (shaft B).image F = arm B := by
    rw [arm,shaft,image_image]
    apply image_congr
    intro y _
    apply Complex.ext <;> simp [F]
  unfold axesModel model
  rw [doubled_image hF,image_union,ha,hb,union_comm]

theorem singleton_cross_pencil (ht : 1 < t) (hm : 0 < m) (hn : 0 < n)
    (hh : m=1 ∨ n=1) : Bipencil (axesModel (powers t m) (powers t n)) := by
  have h₁ : powers t 1 = {1} := by simp [powers]
  rcases hh with rfl|rfl
  · refine ⟨changeAxes 0 1 1 0 0 0 (by norm_num),_,card_pos.mp (by rwa [powers_card ht]),Pos.powers ht n,?_⟩
    rw [swap_axes_model,h₁]
  refine ⟨AffineEquiv.refl ℝ ℂ,_,card_pos.mp (by rwa [powers_card ht]),Pos.powers ht m,?_⟩
  rw [h₁]
  exact image_id

theorem two_empty_rows_pencil : Bipencil (rowModel 2 0 0) := by
  let F := changeAxes (-1) 1 1 0 0 0 (by norm_num)
  have hF : F 0 = 0 := by apply Complex.ext <;> simp [F]
  have h₁ : F (spoke 0) = 1 := by apply Complex.ext <;> simp [F,spoke]
  have h₂ : F (spoke 1) = I := by apply Complex.ext <;> simp [F,spoke]
  have hr : row 2 = {spoke 0,spoke 1} := by
    rw [row,show range 2={0,1} from by decide]
    simp
  refine ⟨F,{1},singleton_nonempty _,by intro x hx;simp_all,?_⟩
  unfold rowModel axesModel model
  rw [doubled_image hF,hr]
  simp [arm,shaft,halves,h₁,h₂]

end Directions.Critical
