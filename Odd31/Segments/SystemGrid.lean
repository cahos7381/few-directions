/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemExtremal
public import Odd31.Segments.SystemDelete

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! An integral 17-point configuration and its 16-point corner deletion. -/

namespace System

open Atlas

namespace Grid

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def corner : ℂ := ⟨-3,-4⟩

def pts : List ℂ :=
  [0,⟨3,2⟩,⟨3,4⟩,⟨0,1⟩,⟨0,2⟩,⟨-3,4⟩,⟨-3,2⟩,⟨-1,0⟩,⟨-3,0⟩,⟨-3,-2⟩,⟨-3,-4⟩,⟨0,-1⟩,⟨0,-2⟩,⟨3,-4⟩,⟨3,-2⟩,⟨1,0⟩,⟨3,0⟩]

def full := pts.toFinset

def cut := full.erase corner

def T : PlaneMap := changeAxes 3 3 2 4 0 0 (by norm_num)

theorem chart_point (z : ℂ) : T z = ⟨3 * z.re + 3 * z.im, 2 * z.re + 4 * z.im⟩ := by
  apply Complex.ext <;> simp [T]

theorem chart_list : ((vectors Double.q).map (V.eval Double.q.1)).map T = pts := by
  change ((vectors rational23).map (V.eval 1)).map T = pts
  norm_num [vectors,rational23,pts,origin,V.neg,chart_point,V.eval,Complex.ext_iff]

theorem chart : (atIndex 23).image T = full := by
  change (Atlas.model Double.q).image T = _
  rw [←eq_model,board,←List.toFinset_map,chart_list]
  rfl

theorem full_info : Critical full ∧ full.card = 17 ∧ (lines full).card = 16 ∧ Optimal full 14 := by
  rw [←chart,card_image_of_injective _ T.injective,info23.2.1,card_lines_affine,
    info23.1.exact_count,info23.2.1,optimal_image_iff]
  exact ⟨affine_critical info23.1 T,rfl,rfl,optimum23⟩

theorem full_neg : ∀ z ∈ full, 0+0-z ∈ full := by
  rw [←chart]
  change ∀ z ∈ (Atlas.model Double.q).image T, 0+0-z ∈ (Atlas.model Double.q).image T
  unfold Atlas.model points
  rw [doubled_image (F:=T) (by apply Complex.ext <;> simp [T])]
  intro z hz
  simp only [zero_add,zero_sub,doubled,mem_insert,mem_union] at hz ⊢
  rcases hz with rfl|hz|hz
  · exact Or.inl neg_zero
  · exact Or.inr (Or.inr (mem_image_of_mem _ hz))
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  exact Or.inr (Or.inl (by simpa using hw))

theorem corner_mem : corner ∈ full := List.mem_toFinset.mpr (List.getElem_mem
  (l:=pts) (n:=10) (by decide))

private def rest : List ℂ :=
  [0,⟨3,2⟩,⟨3,4⟩,⟨0,1⟩,⟨0,2⟩,⟨-3,4⟩,⟨-3,2⟩,⟨-1,0⟩,⟨-3,0⟩,⟨-3,-2⟩,⟨0,-1⟩,⟨0,-2⟩,⟨3,-4⟩,⟨3,-2⟩,⟨1,0⟩,⟨3,0⟩]

private theorem extreme (z : ℂ) (hz : z ∈ rest.toFinset) : corner.re+corner.im < z.re+z.im := by
  simp only [List.mem_toFinset,rest,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [corner]

private theorem cut_eq : cut = rest.toFinset := by
  have hi : full = insert corner rest.toFinset := by
    simp only [full,pts,corner,rest,List.toFinset_cons,Finset.insert_comm]
  rw [cut,hi,erase_insert]
  exact fun h => lt_irrefl _ (extreme _ h)

theorem delete_corner : Corner full corner := by
  apply corner_of_sum
  change ∀ z ∈ cut, _
  rw [cut_eq]
  exact extreme

theorem cut_directions : codes cut = codes full :=
  codes_erase (o:=0) (List.mem_toFinset.mpr List.mem_cons_self)
    full_neg (by norm_num [corner,Complex.ext_iff])

def remaining := (vectors Double.q).eraseIdx 10

theorem chart_cut : (board Double.q.1 remaining).image T = cut := by
  rw [board,←List.toFinset_map,remaining,←List.eraseIdx_map,←List.eraseIdx_map,
    chart_list,cut_eq]
  rfl

private theorem cut_witness :
    witness Double.q.1 remaining (strokes Double.q Lower.list23) = true := by decide +kernel

theorem cut_lower : HasSize cut 14 := by
  rw [←chart_cut,hasSize_image_iff]
  exact HasSize.witness cut_witness

theorem cut_info : cut.card = 16 ∧ (lines cut).card = 16 ∧ Optimal cut 14 := by
  refine ⟨?_,?_,cut_lower,fun m hm => full_info.2.2.2.2 m (hm.corner delete_corner)⟩
  · rw [cut,card_erase_of_mem corner_mem,full_info.2.1]
  rw [card_lines,cut_directions,←card_lines,full_info.2.2.1]

theorem optimal_iff {P : Finset ℂ} (h : Critical P) :
    Optimal P (P.card-3) ↔ ∃ F : PlaneMap, P.image F = full := by
  rw [optimum_two_iff h,TwoMiss,←affineClass_eq,←chart,affineClass_image]

end Grid

end System


end Directions.Critical
