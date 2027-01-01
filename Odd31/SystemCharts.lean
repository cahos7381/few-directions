/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemGrid
public import Odd31.Segments.SystemGeometry

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Compact coordinates for all four extremal classes. -/

namespace System

open Atlas

namespace Charts

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def shear (k : ℝ) : PlaneMap := changeAxes 0 1 1 k 0 0 (by norm_num)

theorem shear_point (k : ℝ) (z : ℂ) : shear k z = ⟨z.im,z.re+k*z.im⟩ := by
  apply Complex.ext <;> simp [shear]

def list13 : List ℂ :=
  [0,⟨0,1⟩,⟨1,2⟩,⟨3,2⟩,⟨1,0⟩,⟨3,0⟩,⟨3,-2⟩,⟨1,-2⟩,⟨0,-1⟩,⟨-1,-2⟩,⟨-3,-2⟩,⟨-1,0⟩,⟨-3,0⟩,⟨-3,2⟩,⟨-1,2⟩]

def form13 := list13.toFinset

theorem chart13 : (atIndex 13).image (shear 2) = form13 := by
  change (Atlas.model rational13).image (shear 2) = _
  rw [←eq_model,board,←List.toFinset_map]
  change (((vectors rational13).map (V.eval 1)).map (shear 2)).toFinset = list13.toFinset
  congr 1
  norm_num [vectors,rational13,list13,origin,V.neg,shear_point,V.eval,Complex.ext_iff]

def list41 : List ℂ :=
  [0,⟨0,1⟩,⟨1,3⟩,⟨3,5⟩,⟨1,1⟩,⟨3,3⟩,⟨3,1⟩,⟨3,-1⟩,⟨1,-1⟩,⟨3,-3⟩,⟨3,-5⟩,⟨1,-3⟩,⟨0,-1⟩,⟨-1,-3⟩,⟨-3,-5⟩,⟨-1,-1⟩,⟨-3,-3⟩,⟨-3,-1⟩,⟨-3,1⟩,⟨-1,1⟩,⟨-3,3⟩,⟨-3,5⟩,⟨-1,3⟩]

def form41 := list41.toFinset

theorem chart41 : (atIndex 41).image (shear 3) = form41 := by
  change (Atlas.model rational41).image (shear 3) = _
  rw [←eq_model,board,←List.toFinset_map]
  change (((vectors rational41).map (V.eval 1)).map (shear 3)).toFinset = list41.toFinset
  congr 1
  norm_num [vectors,rational41,list41,origin,V.neg,shear_point,V.eval,Complex.ext_iff]

def radius : ℝ := 2 + Real.sqrt 5

def rotate : PlaneMap :=
  changeAxes 1 (-1) radius radius 0 0 (by unfold radius;linarith [Real.sqrt_nonneg 5])

theorem rotate_point (z : ℂ) : rotate z = ⟨z.re-z.im,radius*z.re+radius*z.im⟩ := by
  apply Complex.ext <;> simp [rotate,sub_eq_add_neg]

def list89 : List ℂ :=
  [0,⟨1,radius⟩,⟨-1,radius⟩,⟨-1,1⟩,⟨-radius,radius⟩,⟨-radius,1⟩,
   ⟨-radius,-1⟩,⟨-1,-1⟩,⟨-radius,-radius⟩,⟨-1,-radius⟩,⟨1,-radius⟩,
   ⟨1,-1⟩,⟨radius,-radius⟩,⟨radius,-1⟩,⟨radius,1⟩,⟨1,1⟩,⟨radius,radius⟩]

def form89 := list89.toFinset

theorem chart89 : (atIndex 89).image rotate = form89 := by
  change (Atlas.model extras24).image rotate = _
  rw [←eq_model,board,←List.toFinset_map]
  change (((vectors extras24).map (V.eval 5)).map rotate).toFinset = list89.toFinset
  congr 1
  norm_num [vectors,extras24,list89,origin,V.neg,rotate_point,V.eval,Complex.ext_iff,radius]
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  repeat' apply And.intro
  all_goals nlinarith

def four : Finset ℝ := {1,-1,radius,-radius}

theorem golden_grid : form89 = insert 0 ((four ×ˢ four).image (fun p => (⟨p.1,p.2⟩ : ℂ))) := by
  apply eq_of_subset_of_card_le
  · intro z hz
    simp only [form89,list89,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem_insert_self ..
    all_goals
      apply mem_insert_of_mem
      apply mem_image.mpr
      refine ⟨(_, _),?_,rfl⟩
      simp [four,radius]
  rw [←chart89,card_image_of_injective _ rotate.injective,info89.2.1]
  have hc : four.card ≤ 4 := by
    unfold four
    exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ (card_le_two))))
  refine (card_insert_le ..).trans (Nat.succ_le_succ (card_image_le.trans ?_))
  rw [card_product]
  exact Nat.mul_le_mul hc hc

end Charts

open Charts

theorem one_miss_iff {P : Finset ℂ} (h : Critical P) :
    Optimal P (P.card-2) ↔ ∃ F : PlaneMap,
      P.image F = form13 ∨ P.image F = form41 ∨ P.image F = form89 := by
  rw [optimum_one_iff h]
  have ha : affineClass form13 = affineClass (atIndex 13) := by rw [←chart13,affineClass_image]
  have hb : affineClass form41 = affineClass (atIndex 41) := by rw [←chart41,affineClass_image]
  have hc : affineClass form89 = affineClass (atIndex 89) := by rw [←chart89,affineClass_image]
  simp only [OneMiss,List.mem_cons,List.not_mem_nil,or_false,
    or_and_right,exists_or,exists_eq_left,←affineClass_eq,ha,hb,hc]

theorem failure_iff {P : Finset ℂ} (h : Critical P) :
    ¬HasCompleteSystem P ↔ ∃ F : PlaneMap, P.image F = form13 ∨ P.image F = form41 ∨
      P.image F = form89 ∨ P.image F = Grid.full := by
  have hh : ¬HasCompleteSystem P ↔ SystemObstruction P := (and_iff_right h).symm.trans critical_system_iff
  rw [hh,obstruction_iff,
    ←optimum_one_iff h,←optimum_two_iff h,one_miss_iff h,Grid.optimal_iff h]
  simp only [exists_or,or_assoc]

end System


end Directions.Critical
