/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeHeightVectors

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

open Label

namespace Heights

/-! Assigning any prescribed positive multiplicities to the heights.
One point is reserved at each of the first two heights. -/

variable {d r n : ℕ}

theorem assignment {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    (hn : ∑ i, m i=n) :
    ∃ f : Fin n → ι, ∀ i, (univ.filter fun j => f j=i).card=m i := by
  let E := (Fintype.equivFinOfCardEq (α:=Σ i, Fin (m i)) (by simpa using hn)).symm
  let f (j : Fin n) := (E j).1
  refine ⟨f,?_⟩
  intro i
  let g (a : Fin (m i)) := E.symm ⟨i,a⟩
  have hg : Function.Injective g := by
    intro a b he
    have hh := E.symm.injective he
    exact eq_of_heq (Sigma.mk.inj hh).2
  have hs : (univ.filter fun j => f j=i)=univ.image g := by
    ext j
    obtain ⟨⟨k,a⟩,rfl⟩ := E.symm.surjective j
    simp only [mem_filter,mem_univ,true_and,f,E.apply_symm_apply,mem_image,g]
    constructor
    · rintro rfl
      exact ⟨a,rfl⟩
    rintro ⟨b,he⟩
    exact (Sigma.mk.inj (E.symm.injective he)).1.symm
  rw [hs,card_image_of_injective _ hg,card_univ,Fintype.card_fin]

def reserve (base : Fin d) (l : Option (Fin d)) :=
  (if l=none then 1 else 0)+(if l=some base then 1 else 0 : ℕ)

theorem reserve_sum (base : Fin d) : ∑ l, reserve base l=2 := by
  simp [reserve,sum_add_distrib]

theorem reserve_le (base : Fin d) (l : Option (Fin d)) : reserve base l≤1 := by
  cases l with
  | none => simp [reserve]
  | some i => by_cases h : i=base <;> simp [reserve,h]

theorem slots (base : Fin d) (m : Option (Fin d) → ℕ) (hm : ∀ l, 0<m l)
    (hn : ∑ l, m l=n+2) :
    ∃ f : Fin n → Option (Fin d),
      (∀ i, i=base ∨ ∃ j, f j=some i) ∧
      ∀ l, (univ.filter fun j => f j=l).card+reserve base l=m l := by
  have h (l) : reserve base l≤m l := (reserve_le base l).trans (hm l)
  let M l := m l-reserve base l
  have hc : ∑ l, M l=n := by
    have he : (∑ l, M l)+(∑ l, reserve base l)=∑ l, m l := by
      rw [←sum_add_distrib]
      exact sum_congr rfl fun l _ => Nat.sub_add_cancel (h l)
    rw [reserve_sum,hn] at he
    omega
  obtain ⟨f,hf⟩ := assignment M hc
  have he (l) : (univ.filter fun j => f j=l).card+reserve base l=m l := by
    rw [hf]
    exact Nat.sub_add_cancel (h l)
  refine ⟨f,?_,he⟩
  intro i
  by_cases hi : i=base
  · exact Or.inl hi
  have hu : 0<(univ.filter fun j => f j=some i).card := by
    have ht := he (some i)
    simp [reserve,hi] at ht
    exact ht.symm ▸ hm _
  obtain ⟨j,hj⟩ := card_pos.mp hu
  exact Or.inr ⟨j,(mem_filter.mp hj).2⟩

theorem selector (hr : 0<r) (hn : r≤n) :
    ∃ f : Fin n → Fin r, Function.Surjective f := by
  let f (i : Fin n) : Fin r := if h : i.val<r then ⟨i.val,h⟩ else ⟨0,hr⟩
  exact ⟨f,fun j => ⟨Fin.castLE hn j,by simp [f]⟩⟩

end Heights

end Directions.Critical.ComplexGap.Levels.Free
