/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Heights.FreeHeightMaximal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

open Label

namespace Heights

/-! A template with a fixed profile has full axes. Equality in the
direction bound rules out every nonhorizontal collinear triple. -/

variable {d s : ℕ} {q : Fin d → ℂ} {m : Option (Fin d) → ℕ} {T : Finset Point}

theorem Profile.level (h : Profile T q m) (l : Option (Fin d)) :
    ∃ x∈T, x.2=ordinate q l :=
  mem_image.mp (show ordinate q l∈T.image Prod.snd by
    rw [h.heights];exact mem_image_of_mem _ (mem_univ _))

theorem Profile.label (h : Profile T q m) {x : Point} (hx : x∈T) :
    ∃ l, x.2=ordinate q l := by
  have hh : x.2∈T.image Prod.snd := mem_image_of_mem _ hx
  rw [h.heights] at hh
  obtain ⟨l,_,hl⟩ := mem_image.mp hh
  exact ⟨l,hl.symm⟩

theorem Profile.full (h : Profile T q m) (hd : 0<d) (hq : Positive q) :
    ∃ p z, Full T p z q := by
  let a : Fin d := ⟨0,hd⟩
  obtain ⟨p,hp,hp'⟩ := h.level none
  obtain ⟨z,hz,hz'⟩ := h.level (some a)
  refine ⟨p,z,⟨⟨fun x hx => ?_,hp,hz,?_⟩,hd,hq.independent,?_⟩,?_⟩
  · obtain ⟨l,hl⟩ := h.label hx
    rw [hl]
    exact hq.nz _
  · rw [hp',hz']
    exact hq.injective.ne (by simp)
  · intro i
    obtain ⟨x,hx,hx'⟩ := h.level (some i)
    exact ⟨x,hx,by simp [hp',hx',ordinate]⟩
  intro x hx
  obtain ⟨l,hl⟩ := h.label hx
  rw [hp',hl]
  cases l with
  | none => exact Or.inl (div_self one_ne_zero)
  | some i => exact Or.inr ⟨i,by simp [ordinate]⟩

theorem DistinctCross.no_third (h : DistinctCross T) {x y z : Point}
    (hx : x∈T) (hy : y∈T) (hz : z∈T) (hxy : x.2≠y.2)
    (hxz : x.2≠z.2) (he : determinant x y z=0) : y=z := by
  have hu : ComplexGap.slope x y=ComplexGap.slope x z := by
    rw [ComplexGap.slope,ComplexGap.slope,ite_eq_right hxy,ite_eq_right hxz,Option.some.injEq,
      div_eq_div_iff (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz)]
    unfold determinant at he
    linear_combination -he
  rcases h _ hx _ hy _ hx _ hz hxy hxz hu with hh|hh
  · exact hh.2
  exact (hxz (congrArg Prod.snd hh.1)).elim

theorem DistinctCross.ordinary (h : DistinctCross T) {x y z : Point}
    (hx : x∈T) (hy : y∈T) (hz : z∈T) (hxy : x.2≠y.2)
    (he : determinant x y z=0) : z=x ∨ z=y := by
  by_cases hxz : x.2=z.2
  · have hyz := fun he : y.2=z.2 => hxy (hxz.trans he.symm)
    have hf : determinant y x z=0 := by
      unfold determinant at *
      linear_combination -he
    exact Or.inl (h.no_third hy hx hz hxy.symm hyz hf).symm
  exact Or.inr (h.no_third hx hy hz hxy hxz he).symm

theorem DistinctCross.nonflat (h : DistinctCross T) (ht : 3≤T.card)
    {x y : Point} (hx : x∈T) (hy : y∈T) (hxy : x.2≠y.2) : ¬Fibres.Flat T := by
  intro hf
  have hu : T⊆{x,y} := by
    intro z hz
    rw [mem_insert,mem_singleton]
    exact h.ordinary hx hy hz hxy (hf x hx y hy z hz)
  have hv := card_le_card hu
  rw [card_pair (fun h => hxy (congrArg Prod.snd h))] at hv
  omega

end Heights

end Directions.Critical.ComplexGap.Levels.Free
