/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalFamilies
public import Lift30.Incidence.CapLine

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex BandGap.Lift

namespace Seven

variable {P : Finset ℂ} {B : ℕ}

theorem carry (h : LineBound P B) (F : PlaneMap) : LineBound (P.image F) B := by
  intro X hX hh
  obtain ⟨p,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hh
  rw [← card_image_of_injective X F.symm.injective]
  refine h.by_diff (p:=F.symm p) (v:=F.symm.linear v) ?_ ?_
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (hX hx)
    rwa [F.symm_apply_apply]
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨t,ht⟩ := hv x hx
  change x = t • v + p at ht
  exact ⟨t,by rw [affine_sub,ht,add_sub_cancel_right,map_smul]⟩

theorem horizontal_count (h : LineBound P B) (y : ℝ) :
    (P.filter fun z => z.im = y).card ≤ B := by
  apply h.by_diff (p:=⟨0,y⟩) (v:=1) (filter_subset ..)
  intro z hz
  refine ⟨z.re,?_⟩
  apply Complex.ext <;> simp [(mem_filter.mp hz).2]

theorem vertical_count (h : LineBound P B) :
    (P.filter fun z => z.re = 0).card ≤ B := by
  apply h.by_diff (p:=0) (v:=I) (filter_subset ..)
  intro z hz
  refine ⟨z.im,?_⟩
  apply Complex.ext <;> simp [(mem_filter.mp hz).2]

theorem axes_count {A H : Finset ℝ} (h : LineBound (axesModel A H) B) :
    (axesModel A H).card ≤ 2*B := by
  let P := axesModel A H
  have hs : P ⊆ (P.filter fun z => z.im=0) ∪ (P.filter fun z => z.re=0) := by
    intro z hz
    simp only [mem_union,mem_filter,hz,true_and]
    rcases mem_model.mp hz with rfl|⟨x,_,rfl⟩|⟨x,_,rfl⟩|hh|hh
    · simp
    · left; simp
    · left; simp
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hh
      right; simp
    obtain ⟨x,_,he⟩ := mem_image.mp hh
    right
    rw [← neg_neg z,←he]
    simp
  rw [two_mul]
  exact ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add (horizontal_count h _) (vertical_count h))

theorem rows_count {r m n : ℕ} (h : LineBound (rowModel r m n) B) :
    (rowModel r m n).card ≤ 3*B := by
  let P := rowModel r m n
  let R (y : ℝ) := P.filter fun z => z.im = y
  have hs : P ⊆ R 0 ∪ R 1 ∪ R (-1) := by
    intro z hz
    simp only [R,mem_union,mem_filter,hz,true_and]
    rcases mem_model.mp hz with rfl|⟨x,_,rfl⟩|⟨x,_,rfl⟩|hh|hh
    · simp
    · left;left;simp
    · left;left;simp
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hh
      exact Or.inl (Or.inr rfl)
    obtain ⟨x,_,he⟩ := mem_image.mp hh
    right
    rw [← neg_neg z,←he]
    rfl
  have h₂ := (card_union_le (R 0) (R 1)).trans
    (Nat.add_le_add (horizontal_count h _) (horizontal_count h _))
  rw [show 3*B = B+B+B by omega]
  exact ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add h₂ (horizontal_count h _))

end Seven

/-- Every configuration in one of the three linear families has at least
one third of its points on an affine line. -/
theorem LinearFamilies.size_le {P : Finset ℂ} {B : ℕ} (h : LinearFamilies P)
    (hb : LineBound P B) : P.card ≤ 3*B := by
  rcases h with ⟨F,A,_,_,he⟩|⟨F,q,m,n,_,_,_,he⟩|⟨F,r,m,n,_,he⟩
  · rw [← card_image_of_injective P F.injective,he]
    have hh := Seven.carry hb F
    rw [he] at hh
    exact (Seven.axes_count hh).trans (by omega)
  · rw [← card_image_of_injective P F.injective,he]
    have hh := Seven.carry hb F
    rw [he] at hh
    exact (Seven.axes_count hh).trans (by omega)
  rw [← card_image_of_injective P F.injective,he]
  have hh := Seven.carry hb F
  rw [he] at hh
  exact Seven.rows_count hh

end Directions.Critical
