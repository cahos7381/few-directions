/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Assembly.AtlasCycle
public import Critical31.CentrexFamilies

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

/-! Recover a point set in the Cartesian frame of its first two
primitive rays. Both inclusion directions use the actual points. -/

open Atlas

variable (C : IndexedSpokes)

theorem board_mem (l : ℤ) {k a : ℕ} (hk : k < C.s) (ha : a < C.d (l+k)) :
    C.chartPt l k a ∈ shape (C.board l) (C.chartPt l) := by
  apply mem_insert_of_mem
  apply mem_union_left
  refine List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨_,
    List.mem_map.mpr ⟨k,List.mem_range.mpr (by rwa [board_length]),rfl⟩,
    List.mem_map.mpr ⟨a,List.mem_range.mpr (by rwa [board_n _ _ hk]),rfl⟩⟩)

theorem board_contains (l j : ℤ) {x : ℝ} (hx : x ∈ C.A j) :
    frame (C.p l) (C.p (l+1)) (x • C.p j) ∈ shape (C.board l) (C.chartPt l) := by
  let f (i : ℤ) := ∀ x ∈ C.A i,
    frame (C.p l) (C.p (l+1)) (x • C.p i) ∈ shape (C.board l) (C.chartPt l)
  have hp : Function.Periodic f (C.s:ℤ) := by
    intro i
    unfold f
    rw [C.period,C.turn]
    have hh (u : ℂ) : frame (C.p l) (C.p (l+1)) (-u) = -frame (C.p l) (C.p (l+1)) u := by
      rw [show -u = (-1:ℝ) • u by simp,frame_smul,neg_one_smul]
    simp only [smul_neg,hh]
    apply propext
    constructor
    · intro g a ha
      simpa only [neg_neg,shape] using neg_doubled (g a ha)
    exact fun g a ha => neg_doubled (g a ha)
  have hs : (0:ℤ)<C.s := by have := C.two; omega
  let k := ((j-l) % (C.s:ℤ)).toNat
  have hk : k < C.s := by have := Int.emod_lt_of_pos (j-l) hs;unfold k;omega
  have he : l+(k:ℤ) + ((j-l)/(C.s:ℤ)) • (C.s:ℤ) = j := by
    rw [zsmul_eq_mul,Int.cast_id,show (k:ℤ)=(j-l)%(C.s:ℤ) from Int.toNat_of_nonneg
      (Int.emod_nonneg _ hs.ne'),add_assoc,mul_comm ((j-l)/(C.s:ℤ)),Int.emod_add_mul_ediv]
    omega
  have h : f (l+k) := by
    intro y hy
    have h₁ := C.board_mem l hk (idx_lt hy)
    rwa [chartPt,pt,idx_value hy] at h₁
  have h₁ := hp.zsmul ((j-l)/(C.s:ℤ)) (l+k)
  rw [he] at h₁
  exact (h₁.symm ▸ h : f j) x hx

end IndexedSpokes

namespace ScaledFan

open Atlas IndexedSpokes

variable {P : Finset ℂ} (C : ScaledFan P)

theorem board_image (l : ℤ) (ht : C.T=1) :
    ∃ F : PlaneMap, P.image F = shape (C.indexed.board l) (C.indexed.chartPt l) := by
  let L : ℂ →ₗ[ℝ] ℂ :=
    { toFun := IndexedSpokes.frame (C.p l) (C.p (l+1))
      map_add' := frame_add _ _
      map_smul' := fun r x => frame_smul _ _ x r }
  have hd := (C.indexed.adj_pos l).ne'
  let E := LinearEquiv.ofBijective L ⟨frame_inj hd,frame_onto hd⟩
  refine ⟨E.toAffineEquiv,?_⟩
  change P.image E = shape (C.indexed.board l) (C.indexed.chartPt l)
  apply Subset.antisymm
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    by_cases he : y=0
    · rw [he,map_zero];exact mem_insert_self ..
    obtain ⟨i,a,ha,rfl⟩ := C.cover y hy he
    have hm : a/C.u i ∈ C.indexed.A i := mem_image_of_mem _ ha
    have h := C.indexed.board_contains l i hm
    have hf : C.front i = 1 := (C.orient i).elim And.left fun u => u.1.trans ht
    have he := C.forward i (a/C.u i)
    rw [hf,one_smul,div_mul_cancel₀ _ (C.upos i).ne'] at he
    rw [←he]
    exact h
  have h (w : ℂ) (hw : w ∈ (strip (C.indexed.board l) (C.indexed.chartPt l)).flatten.toFinset) :
      w ∈ P.image E ∧ -w ∈ P.image E := by
    obtain ⟨s,hs,hw⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hw)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    have hi' := List.mem_range.mp hi
    have ha' := List.mem_range.mp ha
    rw [board_length] at hi'
    rw [board_n _ _ hi'] at ha'
    obtain ⟨h₁,h₂⟩ := C.row_members ht (l+i) (value_mem ha')
    change E (C.indexed.pt (l+i) a) ∈ _ ∧ -E (C.indexed.pt (l+i) a) ∈ _
    rw [←map_neg]
    exact ⟨mem_image_of_mem _ h₁,mem_image_of_mem _ h₂⟩
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact mem_image.mpr ⟨0,C.bal.mem,map_zero E⟩
  rcases mem_union.mp hz with hz|hz
  · exact (h z hz).1
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  exact (h w hw).2

end ScaledFan

end Directions.Critical
