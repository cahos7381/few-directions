/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Five
public import Fourteen.Gap

/-!
# Consequences of one simultaneous antipode
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion

variable {A : Finset ℂ} {F : Form} {h : ℕ} {x y z : ℂ}

theorem Extremal.sixty (ha : Extremal A) (hx : x ∈ A) (hy : y ∈ A) :
    x^60 = y^60 := by
  have hw := Apex.edge_root (by decide : 0 < 60)
  obtain ⟨i,t,_,rfl⟩ := (extremal_iff hw).mp ha
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rw [mul_pow,mul_pow,(mem_roots (by decide : 0 < 60)).mp (model_roots hw i hu),
    (mem_roots (by decide : 0 < 60)).mp (model_roots hw i hv)]

theorem extremal_domain (hf : F.Proper) (hg : F.Mixed) (hh : 0 < h)
    (hd : (dom F h).card = 14) : Extremal (dom F h) := by
  exact ⟨hd,F,hf,hg,realization hh (filter_subset ..) hd hf hg
    (fun _ hx => (mem_filter.mp hx).2)⟩

theorem paired_torsion (hf : F.Proper) (hg : F.Mixed) (hc : 11 ≤ (torsion F).ncard)
    (hx : x ∈ torsion F) (ha : F.Holds (-x) (-value F x)) :
    ∃ A : Finset ℂ, Extremal A ∧ torsion F = (A : Set ℂ) := by
  obtain ⟨h,hh,he⟩ := realized hf hg
  rw [he,Set.ncard_coe_finset] at hc
  rw [he] at hx
  exact ⟨_,extremal_domain hf hg hh (paired hf hg hh hc hx ha),he⟩

theorem paired_obstruction (hf : F.Proper) (hg : F.Mixed)
    (hx : x ∈ torsion F) (ha : F.Holds (-x) (-value F x))
    (hz : z ∈ torsion F) (hn : z^60 ≠ x^60) : (torsion F).ncard ≤ 10 := by
  by_contra! h
  obtain ⟨A,he,hs⟩ := paired_torsion hf hg h hx ha
  rw [hs] at hx hz
  exact hn (he.sixty hz hx)

theorem dom_mono {k : ℕ} (hh : 0 < h) (hk : 0 < k) (hd : h ∣ k) :
    dom F h ⊆ dom F k := by
  have hsub := roots_mono hh hk hd
  intro z hz
  obtain ⟨hu,w,hw,he⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hsub hu,w,hsub hw,he⟩

end Fourteen
