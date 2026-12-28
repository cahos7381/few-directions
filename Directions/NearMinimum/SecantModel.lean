module

public import Directions.NearMinimum.SecantDirections
public import Directions.Occupancy.RootIncidence

/-!
# Complete single-pole models

Choose an angular step r on a regular h-gon. Delete the near end
of every secant in D and the far end of every other secant.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Solo

open Chord Twin Apex

variable {h r n k : ℕ} {A D : Finset ℂ} {p x y c : ℂ}

def rim (h r : ℕ) (D : Finset ℂ) := keep h (pole h r) D
def figure (h r : ℕ) (D : Finset ℂ) := insert (pole h r) (rim h r D)

structure Form (h r : ℕ) (D : Finset ℂ) : Prop extends Short h r where
  large : 40 < h
  sub : D ⊆ heads h (pole h r)

namespace Form

theorem balanced (f : Form h r D) : Balanced h (pole h r) (rim h r D) :=
  f.external.balanced f.sub

theorem general (f : Form h r D) : General (figure h r D) := f.balanced.general

theorem rim_size (f : Form h r D) : (rim h r D).card + Short.defect h r = h := by
  rw [←f.heads_card];exact f.external.keep_size f.sub

theorem dense (f : Form h r D) : h ≤ (rim h r D).card + 3 := by
  have := f.rim_size
  have := Short.defect_bound h r
  omega

theorem size_eq (f : Form h r D) : (figure h r D).card + Short.defect h r = h+1 := by
  rw [figure,card_insert_of_notMem f.balanced.not_mem]
  have := f.rim_size;omega

theorem enough (f : Form h r D) : 37 ≤ (figure h r D).card := by
  have := f.size_eq;have := f.large;have := Short.defect_bound h r;omega

theorem regular (f : Form h r D) : OneLayer (rim h r D) h := by
  have := f.dense;have := f.large
  exact OneLayer.of_dense f.pos f.balanced.sub (by omega)

theorem directions (f : Form h r D) : (lines (figure h r D)).card+4 = 2*(figure h r D).card :=
  f.balanced.directions f.regular (one_mem_roots f.pos) (edge_pow f.pos r) f.different f.first f.last

theorem inner_eq (f : Form h r D) :
    innerPoints (figure h r D) = arc h (pole h r) \ D := by
  have he := f.balanced.inner (le_trans (by decide) f.enough) (one_mem_roots f.pos)
    (edge_pow f.pos r) f.different f.first f.last
  rw [figure,he]
  ext x
  rw [mem_inter,mem_sdiff]
  exact and_congr_right fun hx => f.external.near_kept hx

theorem inner_size (f : Form h r D) : (innerPoints (figure h r D)).card + D.card + 1 = r := by
  have hd : D ⊆ arc h (pole h r) := f.sub.trans (filter_subset ..)
  rw [f.inner_eq,card_sdiff_add_card_eq_card hd,f.pieces]
  have := f.start;omega

theorem marker (f : Form h r D) : heads h (pole h r) \ rim h r D = D := by
  ext x
  rw [mem_sdiff]
  constructor
  · rintro ⟨hx,hn⟩
    exact by_contra fun h => hn ((f.external.near_kept (mem_filter.mp hx).1).mpr h)
  intro hx
  exact ⟨f.sub hx,fun h => ((f.external.near_kept (mem_filter.mp (f.sub hx)).1).mp h) hx⟩

theorem realize (f : Form h r D) (hn : n + Short.defect h r = h+1) (hk : k+D.card+1 = r) :
    affineClass (figure h r D) ∈ multiClasses n k (2*n-4) := by
  have := f.size_eq;have := f.inner_size;have := f.directions
  exact ⟨_,f.general,by omega,by omega,by omega,rfl⟩

end Form

theorem normalized (hS : Saturated A p h) (hg : General (insert p A)) (hh : 40 < h) :
    ∃ r D, Form h r D ∧ ∃ F : PlaneMap, (insert p A).image F = figure h r D := by
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := hS.contacts
  obtain ⟨r,a,x,hx,h₁,h₂⟩ := ordered_contacts hS.pos (hS.sub ht) (hS.sub hu) hn ht' hu'
  have hx0 := unit_ne (roots_unit hS.pos hx)
  let F := multiplyBy x⁻¹ (inv_ne_zero hx0)
  let B := A.image F
  have hi := inv_mem_roots hS.pos hx
  have hu := roots_unit hS.pos hi
  have hp : x⁻¹*p = pole h r := by rw [pole_identified a hx0 h₁ h₂,inv_mul_cancel_left₀ hx0]
  have he : (insert p A).image F = insert (pole h r) B := by
    rw [image_insert,show F p = pole h r from hp]
  have hG := hg.image_affine F
  rw [he] at hG
  have hr : (roots h).image F = roots h := root_rotation_image hS.pos hi (inv_ne_zero hx0)
  have hs : B ⊆ roots h := (image_mono F hS.sub).trans hr.subset
  have hb : Balanced h (pole h r) B := by
    refine ⟨a.external,?_,?_,?_⟩
    · exact hs
    · intro y hy z hz hc
      exact by_contra fun e => hc.forbidden hG (mem_insert_self ..) (mem_insert_of_mem hy)
        (mem_insert_of_mem hz) (roots_unit hS.pos (hs hy)) (roots_unit hS.pos (hs hz)) a.radius.ne' e
    intro y hy hne
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (hr.symm.subset hy)
    obtain ⟨w,hw,hc⟩ := hS.charge v hv (fun h => hne (mem_image_of_mem F h))
    refine ⟨F w,mem_image_of_mem F hw,?_⟩
    have h' := rotate_through hu hc
    rw [hp] at h'
    exact h'
  exact ⟨r,heads h (pole h r) \ B,⟨a,hh,sdiff_subset⟩,F,he.trans (congrArg (insert _) hb.recover)⟩

end Solo

end Directions
