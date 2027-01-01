/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenFinite
public import Odd31.Even.EvenAsym
public import Odd31.Even.EvenFields
public import Odd31.Even.EvenCoordinates

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

/-- A non-redundant index for every completable even configuration up
to affine equivalence. The infinite part has explicit coordinates and
the finite part is parametrized by point orbits on the sporadic sets. -/
inductive CompletionKey
  | family (k : PunctureKey)
  | sporadic (k : SporadicPuncture)

namespace CompletionKey

def model : CompletionKey → Finset ℂ
  | family k => k.model
  | sporadic k => k.model

def Realizes (k : CompletionKey) (P : Finset ℂ) := ∃ F : PlaneMap, P.image F = k.model

theorem realizes_self (k : CompletionKey) : k.Realizes k.model :=
  ⟨AffineEquiv.refl ℝ ℂ,image_id⟩

theorem Realizes.valid {k : CompletionKey} (h : k.Realizes P) : ∃ a, Completion P a := by
  cases k with
  | family l =>
    obtain ⟨a,ha,hf⟩ := PunctureKey.Realizes.valid (k:=l) h
    exact ⟨a,ha,hf.critical⟩
  | sporadic l =>
    obtain ⟨a,ha,_⟩ := SporadicPuncture.Realizes.valid (k:=l) h
    exact ⟨a,ha⟩

theorem Realizes.unique {k l : CompletionKey} (h : k.Realizes P) (g : l.Realizes P) :
    k=l := by
  cases k with
  | family k =>
    have hk : k.Realizes P := h
    cases l with
    | family l => exact congrArg family (hk.unique (show l.Realizes P from g))
    | sporadic l =>
      exact ((SporadicPuncture.Realizes.valid (k:=l) g).not_family hk.valid).elim
  | sporadic k =>
    have hk : k.Realizes P := h
    cases l with
    | sporadic l => exact congrArg sporadic (hk.unique (show l.Realizes P from g))
    | family l => exact (hk.valid.not_family (PunctureKey.Realizes.valid (k:=l) g)).elim

theorem model_equiv_iff (k l : CompletionKey) :
    (∃ F : PlaneMap, k.model.image F=l.model) ↔ k=l :=
  ⟨fun h => k.realizes_self.unique (show l.Realizes k.model from h),
    fun he => he ▸ k.realizes_self⟩

end CompletionKey

theorem completable_iff_unique :
    (∃ a, Completion P a) ↔ ∃! k : CompletionKey, k.Realizes P := by
  refine ⟨?_,fun h => h.exists.elim (fun _ hk => hk.valid)⟩
  rintro ⟨a,ha⟩
  by_cases hf : FourFamilies (insert a P)
  · obtain ⟨k,hk,-⟩ := punctured_family_iff_unique.mp ⟨a,ha.1,hf⟩
    exact ⟨.family k,hk,fun _ hu => hu.unique hk⟩
  obtain ⟨k,hk,-⟩ := punctured_sporadic_iff_unique.mp ⟨a,ha,hf⟩
  exact ⟨.sporadic k,hk,fun _ hu => hu.unique hk⟩


end Directions.Critical
