module

public import Directions.Conic.SpinPeriod

/-!
# A finite invariant orbit cannot support a strict change at every step
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {G : Type*} [CommGroup G] [DecidableEq G] {A E : Finset G} {s t v x y : G}

def Drift (A : Finset G) (s t : G) :=
  ∃ f : G → ℝ, ∀ v∈A/A, v≠1 → v≠t/s → f v < f (v/(t/s))

theorem DensePair.back (h : DensePair A s t) (hv : v/(t/s)∈A/A) : v∈A/A := by
  have he := h.flip.step hv
  rw [←inv_div t s, div_inv_eq_mul,div_mul_cancel] at he
  exact he

theorem DensePair.group (h : DensePair A s t) (ha : 1∈A) (hd : Drift A s t) :
    IsFiniteSubgroup (A/A) := by
  obtain ⟨f,hf⟩ := hd
  refine ⟨by simpa using (div_mem_div ha ha),?_,?_⟩
  · intro x y hx hy
    by_contra hn
    let C := (A/A).filter fun u => u*y∉A/A
    obtain ⟨v,hv,hm⟩ := C.exists_max_image f ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    have hi : v/(t/s)∈C := by
      refine mem_filter.mpr ⟨h.step hv,fun hh => he (h.back ?_)⟩
      rw [div_mul_eq_mul_div] at hh
      exact hh
    have h₁ : v≠1 := by intro e;apply he;rwa [e,one_mul]
    have h₂ : v≠t/s := by
      intro e
      apply (mem_filter.mp hi).2
      rwa [e,div_self',one_mul]
    exact (hf v hv h₁ h₂).not_ge (hm _ hi)
  intro v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hv
  rw [inv_div]
  exact div_mem_div hy hx

theorem DensePair.side (h : DensePair A s t) (hst : s≠t) (hv : v∈A/A) :
    s*v∈restricted A ∨ t/v∈restricted A := by
  let C := (pairsAt A v).filter fun y => v*y∈defect A t
  have hc : C.card≤(defect A t).card :=
    card_le_card_of_injOn (fun y => v*y) (fun _ hy => (mem_filter.mp hy).2)
      (mul_right_injective v).injOn
  have hn : ¬ pairsAt A v ⊆ defect A s ∪ C := by
    intro hi
    have := (card_le_card hi).trans (card_union_le ..)
    have he := pairs_large hv
    unfold DensePair at h
    omega
  obtain ⟨y,hy,hn⟩ := not_subset.mp hn
  obtain ⟨ha,hb⟩ := mem_filter.mp hy
  rw [mem_union,not_or] at hn
  have hs := outside ha hn.1
  have ht := outside hb (show v*y∉defect A t from fun hh => hn.2 (mem_filter.mpr ⟨hy,hh⟩))
  by_cases he : s/y=v*y
  · right
    have hx : t/(v*y)≠y := by
      intro hu
      apply hst
      have h₁ := congrArg (fun z => z*y) he
      have h₂ := congrArg (fun z => z*(v*y)) hu
      simp only [div_mul_cancel] at h₁ h₂
      exact h₁.trans ((mul_comm _ _).trans h₂.symm)
    exact mem_restricted.mpr ⟨_,ht,_,ha,hx,by rw [div_mul_eq_div_div,div_mul_cancel]⟩
  left
  exact mem_restricted.mpr ⟨_,hs,_,hb,he,by
    rw [mul_comm v,←mul_assoc,div_mul_cancel]⟩

end Turn

end Directions
