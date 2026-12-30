/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichFrames
public import Frontier.Flows.RichPairs
public import Lift30.Flows.LiftSparse

/-!
# A lifted dictionary restricted to short radial edges
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t : ℕ} {d x y : ℂ}

variable {D : Finset ℂ} {G : ℂ → Finset ℂ} {k m H : ℕ}
  {u z p q r : ℂ}

def shortEdge (P : Finset ℂ) (B : ℕ) (x y : ℂ) :=
  (P.filter fun z => code (z-x) = code (y-x)).card ≤ B

def light (P : Finset ℂ) (B : ℕ) (w : Quad) :=
  shortEdge P B w.1 w.2.1 ∧ shortEdge P B w.1 w.2.2.1 ∧ shortEdge P B w.1 w.2.2.2

theorem mate_eq (hp : shortEdge P B x u) (hu : u ∈ P) :
    ∃ i ∈ range B, mate P (code (u-x),i) x = u := by
  let Z := P.filter fun a => code (a-x) = code (u-x)
  let a : Z := ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  let i := Fintype.equivFin Z a
  have hi : i.val < B := i.isLt.trans_le ((Fintype.card_coe Z).le.trans hp)
  refine ⟨i.val,mem_range.mpr hi,?_⟩
  change (if h : i.val < Fintype.card Z then
    ((Fintype.equivFin Z).symm ⟨i.val,h⟩).val else x) = u
  rw [dite_eq_left i.isLt]
  exact congrArg Subtype.val ((Fintype.equivFin Z).symm_apply_apply a)

theorem library_mem (hm : shortEdge P B x u) (hn : shortEdge P B x z) (hf : LineBound.Pinned P x u y z)
    (hu : p ∈ D) (hz : q ∈ D) (hy : r ∈ D)
    (hp' : code (u-x) ∈ G p) (hq' : code (z-x) ∈ G q) (hr' : code (y-x) ∈ G r)
    (h₁ : code (z-y) ∈ pool D G k q r) (h₂ : code (z-u) ∈ pool D G k p q)
    (h₃ : code (y-u) ∈ pool D G k p r) :
    (x,u,y,z) ∈ library P D G B k := by
  obtain ⟨i,hi,he⟩ := mate_eq hm hf.1.move
  obtain ⟨j,hj,he'⟩ := mate_eq hn hf.1.extra
  refine mem_biUnion.mpr ⟨((p,code (u-x),i),(q,code (z-x),j)),
    mem_product.mpr ⟨tag_mem hu hp' hi,tag_mem hz hq' hj⟩,?_⟩
  apply mem_image.mpr
  refine ⟨(x,y),?_,?_⟩
  · refine mem_filter.mpr ⟨mem_product.mpr ⟨hf.1.left,hf.1.right⟩,z,?_,?_⟩
    · exact he.symm ▸ hf
    change Sift.word x (mate P (code (u-x),i) x) y z ∈ dictionary D G k p q
    rw [he]
    exact mem_biUnion.mpr ⟨r,hy,mem_product.mpr ⟨hq',mem_product.mpr
      ⟨hr',mem_product.mpr ⟨h₁,mem_product.mpr ⟨h₂,h₃⟩⟩⟩⟩⟩
  · simp only [he,he']

theorem spoil_mem (hm : shortEdge P B x u) (hn : shortEdge P B x z) (hx : x ∈ P) (hu : u ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hc : (p,q) ∈ crowded D k H) (hu' : code (u-x) ∈ G p) (hz' : code (z-x) ∈ G q) :
    (x,u,y,z) ∈ spoil P D G B k H := by
  obtain ⟨i,hi,he⟩ := mate_eq hm hu
  obtain ⟨j,hj,he'⟩ := mate_eq hn hz
  refine mem_biUnion.mpr ⟨(p,q),hc,mem_image.mpr ⟨((x,y),((code (u-x),i),(code (z-x),j))),
    mem_product.mpr ⟨mem_product.mpr ⟨hx,hy⟩,mem_product.mpr ⟨mem_product.mpr ⟨hu',hi⟩,
      mem_product.mpr ⟨hz',hj⟩⟩⟩,?_⟩⟩
  simp only [he,he']

theorem recorded_sub (k : ℕ) (v : Quad) (hl : light P B v) (h : Recorded P D G H v) :
    v ∈ catalogue P D G B k H := by
  obtain ⟨x,u,y,z⟩ := v
  obtain ⟨hmu,hmy,hmz⟩ := hl
  obtain ⟨hpin,p,hp',q,hq,r,hr,hu,hz,hy,h₁,h₂,h₃⟩ := h
  have hf := hpin.1
  simp only [catalogue,mem_union]
  by_cases h₃' : (p,r) ∈ crowded D k H
  · right
    exact mem_image.mpr ⟨(x,u,z,y),spoil_mem hmu hmy hf.left hf.move hf.extra hf.right
      h₃' hu hy,rfl⟩
  left
  by_cases h₂' : (q,r) ∈ crowded D k H
  · right
    exact mem_image.mpr ⟨(x,z,u,y),spoil_mem hmz hmy hf.left hf.extra hf.move hf.right
      h₂' hz hy,rfl⟩
  left
  by_cases h₁' : (p,q) ∈ crowded D k H
  · right
    exact spoil_mem hmu hmz hf.left hf.move hf.right hf.extra h₁' hu hz
  left
  exact library_mem hmu hmz hpin hp' hq hr hu hz hy (h₂.small hq hr h₂')
    (h₁.small hp' hq h₁') (h₃.small hp' hr h₃')

end Directions.BandGap.Lift.Rich
