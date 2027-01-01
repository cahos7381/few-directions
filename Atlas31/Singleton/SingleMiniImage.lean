/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Singleton.SingleMiniClosed
public import Atlas31.Assembly.AtlasBoard

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

variable (C : IndexedSpokes)

theorem mini_board (hd : ∀ i, C.d i=1) (l : ℤ) :
    Atlas.shape (C.board l) (C.chartPt l) = miniShape C.s (C.window l) := by
  rw [Atlas.shape,miniShape]
  congr 1
  ext z
  simp only [List.mem_toFinset,List.mem_flatten,Atlas.strip,C.board_length]
  constructor
  · rintro ⟨b,hb,hz⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    rw [List.mem_range,C.board_n _ (List.mem_range.mp hi),hd] at ha
    have he : a=0 := by omega
    rw [he,C.chartPt_zero]
    exact List.mem_map.mpr ⟨i,hi,rfl⟩
  intro hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  refine ⟨_,List.mem_map.mpr ⟨i,hi,rfl⟩,List.mem_map.mpr ⟨0,?_,C.chartPt_zero _ _⟩⟩
  rw [List.mem_range,C.board_n _ (List.mem_range.mp hi),hd]
  exact zero_lt_one

end IndexedSpokes

namespace ScaledFan
open IndexedSpokes

variable {P : Finset ℂ} (C : ScaledFan P)

theorem mini_image (ht : C.T=1) (hd : ∀ i, C.indexed.d i=1) (l : ℤ) :
    ∃ F : PlaneMap, P.image F = miniShape C.s (C.indexed.window l) := by
  obtain ⟨F,hF⟩ := C.board_image l ht
  exact ⟨F,hF.trans (C.indexed.mini_board hd l)⟩

theorem mini_listed (H : C.indexed.MiniContext) {l : ℤ}
    (hq : Atlas.Listed Atlas.singles (miniShape C.indexed.s (C.indexed.window l))) :
    Atlas.Listed Atlas.singles P := by
  obtain ⟨F,hF⟩ := C.mini_image H.symm H.single l
  obtain ⟨q,hq,G,hG⟩ := hq
  refine ⟨q,hq,F.trans G,?_⟩
  change P.image (G ∘ F) = _
  rw [←image_image,hF]
  exact hG

end ScaledFan

end Directions.Critical
