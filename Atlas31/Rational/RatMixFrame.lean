/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Graph.CriticalMixedShift
public import Atlas31.Assembly.AtlasClosed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open IndexedSpokes.RatWindow

namespace MixCert.Catalog

/-! Exact recognition of a half-turn after a rational change of basis.
Rows need not start at the same ray or have the same orientation. -/

variable {m : List ℕ} {w : Atlas.Chart} {f : ℕ → ℕ → V} {u v p q : V} {x y : ℂ}

def opposite (p : V) : V := ⟨-p.x,-p.y,p.d⟩

def covered (S T : List V) : Bool :=
  S.all fun p => p.d != 0 && T.any (fun q => p.matchesAt q || p.matchesAt (opposite q))

theorem covered_sound {S T : List V} (h : covered S T = true) :
    doubled (S.map V.eval).toFinset ⊆ doubled (T.map V.eval).toFinset := by
  simp only [covered,List.all_eq_true,Bool.and_eq_true,bne_iff_ne,List.any_eq_true,
    Bool.or_eq_true] at h
  have key (z : ℂ) (hz : z ∈ (S.map V.eval).toFinset) :
      z ∈ (T.map V.eval).toFinset ∨ -z ∈ (T.map V.eval).toFinset := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    obtain ⟨hd,b,hb,hb'⟩ := h a ha
    have hn := at_eval hd
    have hm := List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,hb,rfl⟩ :
      b.eval ∈ T.map V.eval)
    rcases hb' with ht|ht
    · left
      rwa [←(hn.transfer ht).eval_eq]
    right
    have he : (opposite b).eval = -b.eval := by
      apply Complex.ext <;> simp [V.eval,opposite,neg_div]
    rwa [←(hn.transfer ht).eval_eq,he,neg_neg]
  intro z hz
  simp only [doubled,mem_insert,mem_union,mem_image] at hz ⊢
  rcases hz with rfl|hm|⟨z,hz,rfl⟩
  · exact Or.inl rfl
  · rcases key z hm with ht|ht
    · exact Or.inr (Or.inl ht)
    exact Or.inr (Or.inr ⟨-z,ht,neg_neg z⟩)
  rcases key z hz with ht|ht
  · exact Or.inr (Or.inr ⟨z,ht,rfl⟩)
  exact Or.inr (Or.inl ht)

def unpack (p : Atlas.V) : V := ⟨p.xa,p.ya,p.den⟩

def simple (W : List Atlas.V) : Bool :=
  W.all fun p => p.xb == 0 && p.yb == 0

theorem unpack_sound {W : List Atlas.V} (hs : simple W = true) (d : ℕ) :
    (W.map unpack).map V.eval = W.map (Atlas.V.eval d) := by
  simp only [simple,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at hs
  rw [List.map_map]
  apply List.map_congr_left
  intro p hp
  obtain ⟨hx,hy⟩ := hs _ hp
  simp [unpack,V.eval,Atlas.V.eval,hx,hy]

theorem frame_plane (h : det x y ≠ 0) :
    ∃ F : PlaneMap, F 0 = 0 ∧ ∀ z, F z = IndexedSpokes.frame x y z := by
  have hd : x.re*y.im-y.re*x.im ≠ 0 := by rw [mul_comm y.re]; exact h
  let L := changeAxes x.re y.re x.im y.im 0 0 hd
  have he (z : ℂ) : L z = z.re • x + z.im • y := by
    apply Complex.ext <;> simp [L] <;> ring
  refine ⟨L.symm, ?_, ?_⟩
  · apply L.injective
    rw [L.apply_symm_apply,he]
    simp
  intro z
  apply L.injective
  rw [L.apply_symm_apply,he]
  exact decompose x y z h

def footprint (m : List ℕ) (f : ℕ → ℕ → V) (u v : V) : List V :=
  ((List.range m.length).map fun i =>
    (List.range (n m i)).map fun a => reframe u v (f i a)).flatten

theorem footprint_sound (H : Fits m w f) (hu : u.At x) (hv : v.At y)
    (h : det x y ≠ 0) {F : PlaneMap} (he : ∀ z, F z = IndexedSpokes.frame x y z) :
    (footprint m f u v).map V.eval = (Atlas.strip m w).flatten.map F := by
  rw [footprint,Atlas.strip,List.map_flatten,List.map_flatten,List.map_map,List.map_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply,List.map_map]
  apply List.map_congr_left
  intro a ha
  rw [Function.comp_apply,Function.comp_apply,he]
  exact (reframe_sound hu hv (H _ _ (List.mem_range.mp hi) (List.mem_range.mp ha)) h).eval_eq

def identifies (m : List ℕ) (f : ℕ → ℕ → V) (q : Atlas.Spec) (u v : V) : Bool :=
  let S := footprint m f u v
  let T := q.2.flatten.map unpack
  u.d != 0 && v.d != 0 && u.cross v != 0 && simple q.2.flatten && covered S T && covered T S

theorem identifies_sound {Q : Atlas.Spec} (H : Fits m w f)
    (h : identifies m f Q u v = true) :
    ∃ F : PlaneMap, (Atlas.shape m w).image F = Atlas.model Q := by
  simp only [identifies,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨hu,hv⟩,hd⟩,hs⟩,ha⟩,hb⟩ := h
  have hn : det u.eval v.eval ≠ 0 := fun h => hd ((at_eval hu).cross_zero (at_eval hv) h)
  obtain ⟨F,hF,he⟩ := frame_plane hn
  have hh := Subset.antisymm (covered_sound ha) (covered_sound hb)
  rw [footprint_sound H (at_eval hu) (at_eval hv) hn he,unpack_sound hs Q.1,
    List.toFinset_map] at hh
  refine ⟨F,?_⟩
  rw [Atlas.shape,doubled_image hF]
  exact hh

def lookup (A : List Atlas.Spec) (m : List ℕ) (f : ℕ → ℕ → V) (i : ℕ) (u v : V) : Bool :=
  match A[i]? with
  | none => false
  | some q => identifies m f q u v

theorem lookup_sound {A : List Atlas.Spec} {i : ℕ} (H : Fits m w f)
    (h : lookup A m f i u v = true) : Atlas.Listed A (Atlas.shape m w) := by
  unfold lookup at h
  split at h
  · contradiction
  next q he => exact ⟨q,List.mem_of_getElem? he,identifies_sound H h⟩

end MixCert.Catalog

end Directions.Critical
