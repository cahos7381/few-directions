/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderData
public import Odd31.Order.OrderCount

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

/-! For the equal-score pairs of symmetric configurations the two lists
already give corresponding labels. Test every orientation in this order. -/

theorem Enumerates.map {α β : Type*} {L : List α} {S : List β}
    {f : β → ℂ} {P : Finset ℂ} (h : Enumerates S f P) {u : α → β}
    (hs : L.map u = S) : Enumerates L (f ∘ u) P := by
  refine ⟨by rw [←List.map_map,hs,h.image],?_⟩
  rw [←h.card,←hs,List.length_map]

def aligned (q t : Spec) : Bool :=
  let A := sequence q
  let B := sequence t
  let S := A.zip B
  decide (A.length = B.length) &&
    A.all V.good && B.all V.good &&
    S.all fun a => S.all fun b => S.all fun c =>
      a.1.sturn q.1 b.1 c.1 == a.2.sturn t.1 b.2 c.2

theorem aligned_sound {q t : Spec} (hq : q ∈ specs) (ht : t ∈ specs)
    (h : aligned q t = true) : SameOrder (Atlas.model q) (Atlas.model t) := by
  simp only [aligned,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hl,ha⟩,hb⟩,hh⟩ := h
  let S := (sequence q).zip (sequence t)
  have hu : S.map Prod.fst = sequence q := List.map_fst_zip hl.le
  have hv : S.map Prod.snd = sequence t := List.map_snd_zip hl.ge
  have gx (x : V × V) (hm : x ∈ S) : x.1.good = true :=
    ha _ (by rw [←hu]; exact List.mem_map_of_mem hm)
  have gy (x : V × V) (hm : x ∈ S) : x.2.good = true :=
    hb _ (by rw [←hv]; exact List.mem_map_of_mem hm)
  apply ((sequence_ok hq).map hu).same ((sequence_ok ht).map hv)
  intro a h₁ b h₂ c h₃
  exact (V.sturn_eq q.1 (gx a h₁) (gx b h₂) (gx c h₃)).symm.trans
    ((hh a h₁ b h₂ c h₃).trans (V.sturn_eq t.1 (gy a h₁) (gy b h₂) (gy c h₃)))

def witnessed (p : ℕ × ℕ) : Bool :=
  match specs[p.1]?, specs[p.2]? with
  | some q, some t => aligned q t
  | _, _ => false

theorem witnessed_sound {p : ℕ × ℕ} {L : List (Finset ℂ)} (h : witnessed p = true) :
    SameOrder (board (catalogue ++ L) p.1) (board (catalogue ++ L) p.2) := by
  unfold witnessed at h
  split at h
  · next q t hq ht =>
      have hi : p.1 < catalogue.length := by
        rw [catalogue,List.length_map]
        exact (List.getElem?_eq_some_iff.mp hq).choose
      have hj : p.2 < catalogue.length := by
        rw [catalogue,List.length_map]
        exact (List.getElem?_eq_some_iff.mp ht).choose
      rw [board,board,List.getElem?_append_left hi,List.getElem?_append_left hj,catalogue,
        List.getElem?_map,List.getElem?_map,hq,ht]
      exact aligned_sound (List.mem_of_getElem? hq) (List.mem_of_getElem? ht) h
  contradiction

/-- Zero-based equal pairs. The three-member class contributes three pairs. -/
def symmetricTies : List (ℕ × ℕ) :=
  [(0,65),(2,73),(7,71),(66,70),(66,74),(70,74),(81,84),(91,92)]

end OrderTypes

end Directions.Critical
