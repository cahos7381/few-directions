/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Automorphisms.OrderAutoAction

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Symmetry

open Atlas Directions.Critical.System OrderTypes

/-! The point label restricts possible targets. For every possible target
we exhibit a linear map with the required sign. -/

def candidates (L : List V) (R : List Label) (t : Label) : List V :=
  ((L.zip R).filter fun p => p.2 == t).map Prod.fst

def hits (P : Finset ℂ) (t : Label) : Finset ℂ := P.filter fun z => (mark P z == t) = true

structure Guide where
  x : V
  tag : Label
  pairs : List Pair
  motions : List Motion

def enough (L : List V) (d : ℕ) (R : List Label) (G : Guide) (k : ℤ) (r : ℕ) : Bool :=
  let B := candidates L R (adjust k G.tag)
  B.length == r && B.all fun y => G.motions.any (Motion.valid d L k G.x y)

def certify (L : List V) (d : ℕ) (G : Guide) (r s : ℕ) : Bool :=
  let R := compute L d G.pairs
  L.all V.good && (G.pairs.isEmpty || scaled L G.pairs) &&
  L.any (fun p => decide (G.x.sdet d p ≠ 0)) &&
  decide (G.x ∈ candidates L R G.tag) &&
  enough L d R G 1 r && enough L d R G (-1) s

variable {L : List V} {d : ℕ} {P : Finset ℂ} {k : ℤ} {G : Guide}
  {R : List Label} {t : Label} {r s : ℕ}

theorem extract (L : List V) (f : V → ℂ) (P : Finset ℂ) (t : Label) :
    (candidates L ((L.map f).map (mark P)) t).map f =
      (L.map f).filter fun x => mark P x == t := by
  unfold candidates
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons,List.zip_cons_cons,List.filter_cons]
    split <;> simp only [List.map_cons,ih]

theorem selected (h : Enumerates L (V.eval d) P)
    (he : R=(L.map (V.eval d)).map (mark P)) (t : Label) :
    Enumerates (candidates L R t) (V.eval d) (hits P t) := by
  subst R
  have hm := extract L (V.eval d) P t
  have hi : ((candidates L ((L.map (V.eval d)).map (mark P)) t).map (V.eval d)).toFinset =
      hits P t := by
    rw [hm,List.toFinset_filter,h.image,hits]
  have hu : (L.map (V.eval d)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    simp only [List.getElem_map] at hij
    have ht := h.equiv.injective (a₁:=⟨i.val,by simpa using i.isLt⟩)
      (a₂:=⟨j.val,by simpa using j.isLt⟩) (Subtype.ext hij)
    exact Fin.ext (congrArg (fun i : Fin L.length => i.val) ht)
  refine ⟨hi,?_⟩
  rw [←hi,hm,List.toFinset_card_of_nodup (hu.filter _),←hm,List.length_map]

theorem enough_sound (h : Enumerates L (V.eval d) P)
    (he : R=(L.map (V.eval d)).map (mark P)) (hk : k*k=1)
    (hn : mark P (G.x.eval d)=G.tag) (hx : G.x.eval d ∈ P)
    (hu : enough L d R G k r = true) :
    Answer P (G.x.eval d) k (hits P (adjust k G.tag)) ∧
      (hits P (adjust k G.tag)).card = r := by
  simp only [enough,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true] at hu
  obtain ⟨hl,hm⟩ := hu
  have hs := selected h he (adjust k G.tag)
  refine ⟨⟨?_,?_⟩,hs.card.symm.trans hl⟩
  · intro f hf
    exact mem_filter.mpr ⟨hf.maps hx,beq_iff_eq.mpr (by rw [hf.mark hx,hn])⟩
  intro y hy
  rw [←hs.image,List.mem_toFinset,List.mem_map] at hy
  obtain ⟨b,hb,rfl⟩ := hy
  obtain ⟨m,_,hv⟩ := hm b hb
  exact Motion.valid_sound h hk hv

theorem certified (hc : Critical P) (hb : Balanced P 0)
    (h : Enumerates L (V.eval d) P) (hu : certify L d G r s = true) :
    Profile P r s := by
  simp only [certify,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at hu
  obtain ⟨⟨⟨⟨⟨hg,hm⟩,⟨b,_,hd⟩⟩,hx⟩,hf⟩,hi⟩ := hu
  have he := compute_sound h hg hm
  have hx' : G.x.eval d ∈ hits P G.tag := by
    rw [←(selected h he G.tag).image]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem hx)
  obtain ⟨hx',hn⟩ := mem_filter.mp hx'
  have hz : G.x.eval d ≠ 0 := by
    intro hz
    rw [V.sdet_eq,hz] at hd
    simp [det,signReal] at hd
  obtain ⟨hp,hu⟩ := enough_sound h he (by decide) (beq_iff_eq.mp hn) hx' hf
  obtain ⟨hq,hv⟩ := enough_sound h he (by decide) (beq_iff_eq.mp hn) hx' hi
  rw [←hu,←hv]
  exact profile_of_answers hc hb hx' hz hp hq

end Symmetry

end Directions.Critical
