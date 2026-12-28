module

public import Directions.Conic.PencilRows

/-!
# Counting distinct first-point images by matching a row
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Directions.ViewPencils
open Grid

variable {D : Finset ℝ} {L R : ℕ} {u v w e f g : ℝ}

open Wiring Wiring.Sectors
variable {P : Finset ℂ} {a b c p q x y : ℂ} {K i j H d A N Q : ℕ}
  {E : Finset (ℂ × ℂ)} {t r : ℂ × ℂ}

/-- First-point images different from the first endpoint, under one homothety
    preserving both endpoints and at least H points in total. -/
def images (P : Finset ℂ) (H : ℕ) (a b : ℂ) :=
  P.filter fun x => x≠a ∧ ∃ s : ℝ, s≠0 ∧ ∃ m : ℂ, m+s•a=x ∧ m+s•b∈P ∧
      H ≤ (P.filter fun p => m+s•p∈P).card

def slim (P : Finset ℂ) (H : ℕ) :=
  (Sectors.pairs P).filter fun t => (images P H t.1 t.2).card < H

theorem normalized_label (hp : Regular P) (ht : t∈Sectors.pairs P)
    (hi : p∈outside P t) : point (label t p) = atBase t.1 t.2 p := by
  obtain ⟨ha,hb,hab⟩ := pair_mem ht
  obtain ⟨ho,hap,hbp⟩ := outside_mem hi
  apply locate (hp.re_ne ha hb hab) (hp.re_ne ha ho hap) (hp.re_ne hb ho hbp)
  rw [slope_symm _ p,slope_symm _ p]
  exact slope_diff hp ho ha hb hap.symm hbp.symm hab

theorem overlap_bound (hp : Regular P) (ht : t∈Sectors.pairs P) (hr : r∈Sectors.pairs P) :
    (row P t ∩ row P r).card ≤
      ((outside P t).image (atBase t.1 t.2) ∩ (outside P r).image (atBase r.1 r.2)).card := by
  apply card_le_card_of_injOn point
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
    obtain ⟨p,hp',he⟩ := mem_image.mp h₁
    obtain ⟨q,hq',hf⟩ := mem_image.mp h₂
    exact mem_inter.mpr ⟨mem_image.mpr ⟨p,hp',((normalized_label hp ht hp').symm.trans
      (congrArg point he))⟩,mem_image.mpr ⟨q,hq',((normalized_label hp hr hq').symm.trans
      (congrArg point hf))⟩⟩
  intro z hz w hw h
  obtain ⟨p,hp',rfl⟩ := mem_image.mp (mem_inter.mp hz).1
  obtain ⟨q,hq',rfl⟩ := mem_image.mp (mem_inter.mp hw).1
  rw [normalized_label hp ht hp',normalized_label hp ht hq'] at h
  exact congrArg (label t) (atBase_injective (mem_filter.mp ht).2.ne h)

theorem overlap_image (hp : Regular P) (ht : t∈Sectors.pairs P) (hr : r∈Sectors.pairs P)
    (he : slope t.1 t.2=slope r.1 r.2) (hn : t.1≠r.1)
    (h : H ≤ (row P t ∩ row P r).card) : r.1 ∈ images P H t.1 t.2 := by
  obtain ⟨s,hs,m,⟨ha,hb,_⟩,hh⟩ := overlap_motion (mem_filter.mp ht).2.ne
    (mem_filter.mp hr).2.ne hn he (outside_sub (P:=P) t) (outside_sub (P:=P) r)
  obtain ⟨hx,hy,-⟩ := pair_mem hr
  exact mem_filter.mpr ⟨hx,hn.symm,s,hs,m,ha,hb.symm ▸ hy,
    (h.trans (overlap_bound hp ht hr)).trans hh⟩

theorem peer_inj (hp : Regular P) (hs : E ⊆ Sectors.pairs P) (u : ℝ) :
    Set.InjOn (fun t : ℂ × ℂ => t.1) ↑(E.filter fun t => slope t.1 t.2=u) := by
  intro i hi j hj he
  obtain ⟨hi,h₁⟩ := mem_filter.mp hi
  obtain ⟨hj,h₂⟩ := mem_filter.mp hj
  obtain ⟨ha,hb,hab⟩ := pair_mem (hs hi)
  obtain ⟨hx,hy,hxy⟩ := pair_mem (hs hj)
  change i.1 = j.1 at he
  rw [←he] at h₂ hxy
  exact Prod.ext he (Jet.slope_injective hp ha (mem_erase.mpr ⟨hab.symm,hb⟩)
    (mem_erase.mpr ⟨hxy.symm,hy⟩) (h₁.trans h₂.symm))

theorem peer_count (hp : Regular P) (hs : E ⊆ Sectors.pairs P) (u : ℝ) :
    (E.filter fun t => slope t.1 t.2=u).card ≤ P.card :=
  card_le_card_of_injOn Prod.fst (fun _ ht => (pair_mem (hs (mem_filter.mp ht).1)).1)
    (peer_inj hp hs u)

end Directions.ViewPencils
