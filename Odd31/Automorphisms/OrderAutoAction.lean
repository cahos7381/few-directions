/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Automorphisms.OrderAutoFeature
public import Atlas31.Assembly.AtlasRawListed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Symmetry

open Atlas Directions.Critical.System OrderTypes

/-! A linear motion certificate consists of two exact columns and
a list of proposed target indices, one for each source point. -/

open Cert.Mixed.Extras (linear linear_equiv)

structure Motion where
  u : V
  v : V
  targets : List ℕ

variable {L : List V} {d : ℕ} {P : Finset ℂ} {u v a b x : V}
  {k : ℤ} {m : Motion} {D : List ℕ}

def accepts (d : ℕ) (L : List V) (u v x : V) (i : ℕ) : Bool :=
  match L[i]? with
  | some y => Basis.sameImage d u v x y
  | none => false

def Motion.valid (d : ℕ) (L : List V) (k : ℤ) (a b : V) (m : Motion) : Bool :=
  m.u.sdet d m.v == k && m.u.good && m.v.good &&
  Basis.sameImage d m.u m.v a b && L.length == m.targets.length &&
  (L.zip m.targets).all (fun p => accepts d L m.u m.v p.1 p.2)

theorem accepts_sound (h : Enumerates L (V.eval d) P) (hu : u.good=true) (hv : v.good=true)
    {i : ℕ} (hm : accepts d L u v x i = true) :
    linear (u.eval d) (v.eval d) (x.eval d) ∈ P := by
  unfold accepts at hm
  split at hm
  · next y hy =>
      rw [Basis.sameImage_sound hu hv hm,←h.image]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_of_getElem? hy))
  contradiction

theorem Motion.valid_sound (h : Enumerates L (V.eval d) P) (hk : k*k=1)
    (hm : m.valid d L k a b = true) :
    ∃ F : PlaneMap, Signed P P F k ∧ F (a.eval d) = b.eval d := by
  simp only [Motion.valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,V.sdet_eq] at hm
  obtain ⟨⟨⟨⟨⟨hd,hu⟩,hv⟩,ha⟩,hl⟩,hs⟩ := hm
  have hn : det (m.u.eval d) (m.v.eval d) ≠ 0 := by
    intro hz
    rw [signReal_zero.mpr hz] at hd
    rw [←hd] at hk
    contradiction
  obtain ⟨F,hz,he⟩ := linear_equiv hn
  refine ⟨F,?_,(he _).trans (Basis.sameImage_sound hu hv ha)⟩
  have hi : P.image F = P := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ F.injective])
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [←h.image,List.mem_toFinset,List.mem_map] at hx
    obtain ⟨w,hw,rfl⟩ := hx
    have ht : w ∈ (L.zip m.targets).map Prod.fst := by rw [List.map_fst_zip hl.le];exact hw
    obtain ⟨⟨w,i⟩,hwz,rfl⟩ := List.mem_map.mp ht
    rw [he]
    exact accepts_sound h hu hv (hs _ hwz)
  have hm : parity F=k := by
    rw [parity_zero hz,he,he]
    simpa [linear,Complex.ext_iff,det] using hd
  rw [←hm]
  exact plane hi

end Symmetry

end Directions.Critical
