/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeHeightSites

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

open Label

namespace Heights

namespace Config

variable {d n r : ℕ} {q : Fin d → ℂ} (P : Config q n r)

/-! Exact fiber counts for the individual heights. -/

theorem mem_template {x : Point} : x∈P.template ↔ x=first ∨ x=P.second ∨ ∃ i, P.site i=x := by
  simp [template]

theorem first_mem : first∈P.template := mem_insert_self ..

theorem second_mem : P.second∈P.template := mem_insert_of_mem (mem_insert_self ..)

theorem site_mem (i : Fin n) : P.site i∈P.template :=
  mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))

theorem level_of {x : Point} (hx : x∈P.template) :
    ∃ l, x.2=ordinate q l := by
  rcases P.mem_template.mp hx with rfl|rfl|⟨i,rfl⟩
  · exact ⟨none,rfl⟩
  · exact ⟨some P.base,rfl⟩
  exact ⟨P.level i,rfl⟩

theorem at_level (l : Option (Fin d)) : ∃ x∈P.template, x.2=ordinate q l := by
  cases l with
  | none => exact ⟨_,P.first_mem,rfl⟩
  | some i =>
    rcases P.covers i with rfl|⟨j,hj⟩
    · exact ⟨_,P.second_mem,rfl⟩
    exact ⟨_,P.site_mem j,congrArg (ordinate q) hj⟩

theorem heights_eq : P.template.image Prod.snd = univ.image (ordinate q) := by
  ext t
  constructor
  · intro ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨l,hl⟩ := P.level_of hx
    exact mem_image.mpr ⟨l,mem_univ _,hl.symm⟩
  intro ht
  obtain ⟨l,_,rfl⟩ := mem_image.mp ht
  exact mem_image.mpr (P.at_level l)

theorem heights_card : (P.template.image Prod.snd).card=d+1 := by
  rw [P.heights_eq,card_image_of_injective _ P.positive.injective]
  simp

theorem real : RealModel.RealTemplate P.template := by
  intro x hx
  rcases P.mem_template.mp hx with rfl|rfl|⟨i,rfl⟩
  · simp [first]
  · exact ⟨rfl,P.positive.real (some P.base)⟩
  exact ⟨by simp [site,Complex.mul_im,P.real_v],P.positive.real _⟩

theorem pos : ∀ x∈P.template, 0<x.2.re := by
  intro x hx
  obtain ⟨l,hl⟩ := P.level_of hx
  rw [hl]
  exact P.positive.pos _

theorem external {x : Point} (hx : x∈P.template) : x.2≠0 := by
  obtain ⟨l,hl⟩ := P.level_of hx
  rw [hl]
  exact P.positive.nz _

theorem full : Full P.template first P.second q := by
  refine ⟨⟨⟨fun _ hx => P.external hx,P.first_mem,P.second_mem,?_⟩,
    Nat.zero_lt_of_lt P.base.isLt,P.positive.independent,?_⟩,?_⟩
  · exact fun h => P.positive.one_ne _ (inv_eq_one.mp h.symm)
  · intro i
    obtain ⟨x,hx,hh⟩ := P.at_level (some i)
    exact ⟨x,hx,by rw [hh];simp [first,ordinate]⟩
  intro x hx
  obtain ⟨l,hh⟩ := P.level_of hx
  rw [hh]
  cases l with
  | none => exact Or.inl (div_self one_ne_zero)
  | some i => exact Or.inr ⟨i,by simp [first,ordinate]⟩

private theorem inserted {T : Finset Point} {x : Point} (hx : x∉T) (t : ℂ) :
    ((insert x T).filter fun y => y.2=t).card =
      (T.filter fun y => y.2=t).card + (if x.2=t then 1 else 0) := by
  rw [filter_insert]
  by_cases h : x.2=t
  · rw [ite_eq_left h,ite_eq_left h,card_insert_of_notMem (fun hy => hx (mem_filter.mp hy).1)]
  rw [ite_eq_right h,ite_eq_right h,Nat.add_zero]

theorem count (l : Option (Fin d)) :
    (P.template.filter fun x => x.2=ordinate q l).card =
      (univ.filter fun i => P.level i=l).card+reserve P.base l := by
  rw [template,inserted P.first_out,inserted P.no_second,filter_image,
    card_image_of_injective _ P.site_inj]
  have h (i) : (P.site i).2=ordinate q l ↔ P.level i=l := P.positive.injective.eq_iff
  have h₁ : first.2=ordinate q l ↔ l=none :=
    (P.positive.injective.eq_iff (a:=none) (b:=l)).trans eq_comm
  have h₂ : P.second.2=ordinate q l ↔ l=some P.base :=
    (P.positive.injective.eq_iff (a:=some P.base) (b:=l)).trans eq_comm
  simp only [h,h₁,h₂,reserve]
  omega

end Config

end Heights

end Directions.Critical.ComplexGap.Levels.Free
