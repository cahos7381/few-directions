/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderBasic
public import Atlas31.Asymmetric.LowProperty

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

/-! Ordered quadratic coordinates for six asymmetric examples. The remaining
tripod will be compared to the fifth configuration by a point bijection. -/

open Complex ShortAsym

def asym1 : List V :=
  [⟨0,0,0,0,1⟩,
   ⟨1,0,0,0,1⟩,
   ⟨0,0,-1,0,1⟩,
   ⟨-1,0,1,0,1⟩,
   ⟨-2,0,0,0,1⟩,
   ⟨0,0,2,0,1⟩,
   ⟨2,0,-2,0,1⟩]

def asym2 : List V :=
  [⟨0,0,0,0,1⟩,
   ⟨1,0,0,0,1⟩,
   ⟨0,0,-1,0,1⟩,
   ⟨-2,0,-1,1,2⟩,
   ⟨-1,-1,0,0,2⟩,
   ⟨0,0,1,1,2⟩,
   ⟨1,1,-2,0,2⟩]

def asym3 : List V :=
  [⟨0,0,0,0,1⟩,
   ⟨1,0,0,0,1⟩,
   ⟨0,0,-1,0,1⟩,
   ⟨0,-1,1,0,1⟩,
   ⟨2,1,0,0,1⟩,
   ⟨0,-1,0,0,1⟩,
   ⟨0,0,0,1,1⟩,
   ⟨2,0,0,-1,1⟩,
   ⟨-2,-2,0,0,1⟩]

def asym4 : List V :=
  [⟨0,0,0,0,1⟩,
   ⟨1,0,0,0,1⟩,
   ⟨0,0,-1,0,1⟩,
   ⟨-2,0,1,1,2⟩,
   ⟨1,1,-1,-1,2⟩,
   ⟨-1,-1,2,0,2⟩,
   ⟨-3,-1,0,0,2⟩,
   ⟨0,0,3,1,2⟩,
   ⟨3,1,-4,-2,2⟩,
   ⟨-2,-1,2,1,1⟩,
   ⟨4,2,-3,-1,2⟩]

def asym5 : List V :=
  [⟨0,0,0,0,1⟩,
   ⟨1,0,0,0,1⟩,
   ⟨1,1,0,0,2⟩,
   ⟨-1,-1,0,0,2⟩,
   ⟨-3,-1,0,0,2⟩,
   ⟨0,0,-1,0,1⟩,
   ⟨0,0,-1,-1,2⟩,
   ⟨0,0,1,1,2⟩,
   ⟨0,0,3,1,2⟩,
   ⟨-1,0,1,0,1⟩,
   ⟨-1,-1,1,1,2⟩,
   ⟨1,1,-1,-1,2⟩,
   ⟨3,1,-3,-1,2⟩]

def asym7 : List V :=
  [⟨0,0,0,0,1⟩,
   ⟨1,0,0,0,1⟩,
   ⟨1,1,0,0,1⟩,
   ⟨-1,-1,0,0,2⟩,
   ⟨-2,-1,0,0,1⟩,
   ⟨0,0,-1,0,1⟩,
   ⟨0,0,-1,-1,1⟩,
   ⟨0,0,1,1,2⟩,
   ⟨0,0,2,1,1⟩,
   ⟨-1,0,1,0,1⟩,
   ⟨-1,-1,1,1,1⟩,
   ⟨1,1,-1,-1,2⟩,
   ⟨2,1,-2,-1,1⟩]

def armsList (t : ℝ) (L : List ℂ) := 0 :: (L ++ L.map fun z => (-t) • z)

theorem armsList_set (t : ℝ) (L : List ℂ) :
    (armsList t L).toFinset = arms t L.toFinset := by
  rw [armsList,List.toFinset_cons,List.toFinset_append,List.toFinset_map]
  rfl

def tripodList (q t : ℝ) : List ℂ :=
  0 :: [1,-I,I-1].flatMap fun z => [1,q,-t,-(t*q)].map fun a => a • z

theorem tripodList_set (q t : ℝ) : (tripodList q t).toFinset = Tripod.shape q t := by
  ext z
  rw [tripodList,List.toFinset_cons,Tripod.shape,mem_insert,mem_insert]
  apply or_congr_right
  rw [List.mem_toFinset,List.mem_flatMap,mem_image]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact ⟨(x,a),mem_product.mpr ⟨by simpa [Tripod.axes] using hx,
      by simpa [Tripod.coeffs] using ha⟩,rfl⟩
  rintro ⟨⟨x,a⟩,h,rfl⟩
  obtain ⟨hx,ha⟩ := mem_product.mp h
  exact ⟨x,by simpa [Tripod.axes] using hx,List.mem_map.mpr
    ⟨a,by simpa [Tripod.coeffs] using ha,rfl⟩⟩

theorem golden_sqrt : Real.sqrt 5 = 2*g-1 := by
  have hh := g_sq
  rw [show (5:ℝ) = (2*g-1)^2 by nlinarith only [hh],
    Real.sqrt_sq (by linarith [g_pos])]

theorem k_sq : 2*k^2=2*k+1 := by nlinarith only [last.2.2.law]

theorem last_sqrt : Real.sqrt 3 = 2*k-1 := by
  rw [show (3:ℝ) = (2*k-1)^2 by nlinarith only [k_sq],
    Real.sqrt_sq (by linarith [last.1])]

theorem asym1_ok : Enumerates asym1 (V.eval 1) (triangle 2) := by
  refine ⟨?_,by rw [triangle_card (by norm_num)];rfl⟩
  have he : asym1.map (V.eval 1) = armsList 2 [1,-I,((2:ℝ)-1) • I-1] := by
    norm_num [asym1,armsList,V.eval,Complex.ext_iff]
  rw [he,armsList_set]
  simp [triangle,tri]

theorem asym2_ok : Enumerates asym2 (V.eval 5) (triangle g) := by
  refine ⟨?_,by rw [triangle_card g_pos];rfl⟩
  have he : asym2.map (V.eval 5) = armsList g [1,-I,(g-1) • I-1] := by
    norm_num [asym2,armsList,V.eval,Complex.ext_iff,golden_sqrt]
    repeat' first | constructor | nlinarith only [g_sq]
  rw [he,armsList_set]
  simp [triangle,tri]

theorem asym3_ok : Enumerates asym3 (V.eval 2) (spike r) := by
  refine ⟨?_,by rw [spike_card r_pos];rfl⟩
  have he : asym3.map (V.eval 2) = armsList r [1,-I,I-r • (1:ℂ),(r+2) • (1:ℂ)] := by
    norm_num [asym3,armsList,V.eval,Complex.ext_iff,show Real.sqrt 2 = r from rfl]
    repeat' first | constructor | nlinarith only [r_sq]
  rw [he,armsList_set]
  simp [spike,thorn]

theorem asym4_ok : Enumerates asym4 (V.eval 5) (pentagram g) := by
  refine ⟨?_,by rw [pentagram_card g_pos];rfl⟩
  have he : asym4.map (V.eval 5) = armsList (g+1) [1,-I,g • I-1,g • (1-I),I-g • (1:ℂ)] := by
    norm_num [asym4,armsList,V.eval,Complex.ext_iff,golden_sqrt]
    repeat' first | constructor | nlinarith only [g_sq]
  rw [he,armsList_set]
  simp [pentagram,pent]

theorem asym5_ok : Enumerates asym5 (V.eval 5) (Tripod.shape g g) := by
  refine ⟨?_,by rw [golden.2.2.card];rfl⟩
  have he : asym5.map (V.eval 5) = tripodList g g := by
    norm_num [asym5,tripodList,V.eval,Complex.ext_iff,golden_sqrt]
    repeat' first | constructor | nlinarith only [g_sq]
  rw [he,tripodList_set]

theorem asym7_ok : Enumerates asym7 (V.eval 3) (Tripod.shape (k+k) k) := by
  refine ⟨?_,by rw [last.2.2.card];rfl⟩
  have he : asym7.map (V.eval 3) = tripodList (k+k) k := by
    norm_num [asym7,tripodList,V.eval,Complex.ext_iff,last_sqrt]
    repeat' first | constructor | nlinarith only [k_sq]
  rw [he,tripodList_set]

end OrderTypes

end Directions.Critical
