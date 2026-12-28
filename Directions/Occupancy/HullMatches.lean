module

public import Directions.Occupancy.HullEdges

/-!
# A matched conic passes through its three anchors
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Corners

open Grid

variable {S O : Finset ℂ} {a b c d e f p q : ℂ} {i j L : ℕ}

/-- The same elimination as in `conic_from_matches`, retaining all
three anchor points in the conclusion. -/
theorem through_three (hd : turn a b c ≠ 0) (hne : det (b-a) (e-d) ≠ 0)
    (hm : ∀ x ∈ O, ∃ y, Matches a b c d e f x y) :
    OnConic (insert a (insert b (insert c O))) := by
  let F := frame a b c hd
  let u := F e - F d
  let v := F f - F d
  let D := turn a b c
  apply OnConic.pull (F := F)
  refine ⟨-u.im,u.re - v.im,v.re,D*u.im,-(D*v.re),0,Or.inl ?_,?_⟩
  · have hu : u.im = det (b-a) (e-d) := by
      simp only [u,F,sub_im,frame_im,det,sub_re]
      ring
    exact neg_ne_zero.mpr (hu ▸ hne)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  simp only [mem_insert] at hx
  rcases hx with hx|hx|hx|hx
  · rw [hx];simp [F,frame_origin]
  · rw [hx,show (F b).im = 0 from frame_b_im hd,show (F b).re = D from frame_re hd b]
    ring
  · rw [hx,show (F c).re = 0 from frame_c_re hd,show (F c).im = D from frame_im hd c]
    ring
  obtain ⟨y,hy⟩ := hm x hx
  exact Matches.eliminate (D := D) (frame_re hd b) (frame_b_im hd)
    (frame_c_re hd) (frame_im hd c) (hy.normalize hd)

namespace Polygon

variable (a : Polygon S)

theorem det_of_rank (hp : p ∈ S) (hq : q ∈ S) (hi : i < S.card) (hj : j < S.card)
    (hm : p ≠ a.v i) (hn : q ≠ a.v j) (he : a.number p i = a.number q j) :
    det (p-a.v i) (q-a.v j) = 0 :=
  parallel (a.proj hp hi hm) (a.proj hq hj hn)
    (rank_inj _ (a.slope_here hp hi hm) (a.slope_here hq hj hn) he)

theorem matched (hp : p ∈ S) (hq : q ∈ S) (hi : i+2 < S.card) (hj : j+2 < S.card)
    (hm : a.Use p i) (hn : a.Use q j) (he : a.key p i = a.key q j) :
    Matches (a.v i) (a.v (i+1)) (a.v (i+2)) (a.v j) (a.v (j+1)) (a.v (j+2)) p q := by
  simp only [key,Prod.mk.injEq,step] at he
  obtain ⟨h₁,h₂,h₃⟩ := he
  obtain ⟨h₄,h₅,h₆⟩ := hm
  obtain ⟨h₇,h₈,h₉⟩ := hn
  rw [←h₁] at h₂
  have h₂ := gap_inj (a.number_lt hp (by omega) h₄) (a.number_lt hp (by omega) h₅)
    (a.number_lt hq (by omega) h₈) h₂
  rw [←h₂] at h₃
  have h₃ := gap_inj (a.number_lt hp (by omega) h₅) (a.number_lt hp hi h₆)
    (a.number_lt hq hj h₉) h₃
  exact ⟨a.det_of_rank hp hq (by omega) (by omega) h₄ h₇ h₁,
    a.det_of_rank hp hq (by omega) (by omega) h₅ h₈ h₂,
    a.det_of_rank hp hq hi hj h₆ h₉ h₃⟩

theorem three (ho : O ⊆ S) (hi : i+2 < S.card) (hj : j+2 < S.card)
    (hn : det (a.edge i) (a.edge j) ≠ 0) (L : ℕ) :
    ∃ T ⊆ O, OnConic (insert (a.v i) (insert (a.v (i+1)) (insert (a.v (i+2)) T))) ∧
      (a.row O L i ∩ a.row O L j).card ≤ T.card := by
  let T := (a.valid O L i).filter (fun p => a.key p i ∈ a.row O L j)
  have hs : T ⊆ O := (filter_subset ..).trans (filter_subset ..)
  have hh : a.row O L i ∩ a.row O L j ⊆ T.image (fun p => a.key p i) := by
    intro t ht
    obtain ⟨ht,h⟩ := mem_inter.mp ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,h⟩,rfl⟩
  refine ⟨T,hs,?_,(card_le_card hh).trans card_image_le⟩
  apply through_three (a.oriented _ _ _ (by omega) (by omega) hi).ne' hn
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨y,hy,he⟩ := mem_image.mp hx'
  exact ⟨y,a.matched (ho (mem_filter.mp hx).1) (ho (mem_filter.mp hy).1)
    hi hj (a.use_of_valid hx) (a.use_of_valid hy) he.symm⟩

end Polygon

end Corners

end Directions
