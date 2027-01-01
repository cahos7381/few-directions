/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCProfile

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! Several normalizations of a one-sided planar boundary. -/

variable {q : ℂ} {A : Finset ℂ}

def worst (q : ℂ) (A : Finset ℂ) :=
  max (A.image (·+1) \ A).card (A.image (q*·) \ A).card

def outer (q : ℂ) (A : Finset ℂ) :=
  ((A.image (·+1) ∪ A.image (q*·)) \ A).card

def either (q : ℂ) (A : Finset ℂ) :=
  (A.filter fun x => q*x ∉ A ∨ q*x+1 ∉ A).card

theorem between (hq : q≠0) (price : Finset ℂ → ℕ)
    (hl : ∀ A, worst q A ≤ price A) (hu : ∀ A, price A ≤ mismatch q A) :
    Test q price := by
  refine ⟨fun A _ => ?_,fun A _ _ => (hu A).trans (Nat.le_add_left _ _)⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hl A)
  have h : Near A (price A) (q*·) :=
    ⟨fun _ _ he => mul_left_cancel₀ hq he,h₂⟩
  refine ⟨⟨0,hq,by simpa using h⟩,1,one_ne_zero,?_⟩
  exact ⟨fun _ _ he => add_right_cancel he,h₁.trans (by omega)⟩

theorem worst_le (q : ℂ) (A : Finset ℂ) : worst q A ≤ mismatch q A := by
  unfold worst mismatch
  omega

theorem outer_test (hq : q≠0) : Test q (outer q) := by
  apply between hq
  · intro A
    unfold worst outer
    rw [union_sdiff_distrib]
    exact max_le (card_le_card subset_union_left) (card_le_card subset_union_right)
  intro A
  unfold outer mismatch
  rw [union_sdiff_distrib]
  exact card_union_le _ _

theorem either_test (hq : q≠0) : Test q (either q) := by
  constructor
  · intro A _
    have he : exits A q {0,1} = A.filter (fun x => q*x ∉ A ∨ q*x+1 ∉ A) := by
      ext; simp [exits]
    have hu := exits_near (A:=A) (B:={0,1}) (b:=0) (by simp) hq
    have hv := exits_near (A:=A) (B:={0,1}) (b:=1) (by simp) hq
    rw [he] at hu hv
    refine ⟨⟨0,hq,hu⟩,1,one_ne_zero,?_⟩
    have hh := shift (t:=1) hv hu (onto hq 0) (fun _ => by simp)
    exact hh.mono (by unfold either;omega)
  intro A _ _
  let B := A.filter fun x => q*x ∉ A ∨ q*x+1 ∉ A
  let X := A.image (·+1) \ A
  let Y := A.image (q*·) \ A
  have hs : B.image (q*·) ⊆ X.image (·-1) ∪ Y := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hx⟩ := mem_filter.mp hx
    by_cases hm : q*x∈A
    · exact mem_union_left _ (mem_image.mpr ⟨_,mem_sdiff.mpr
        ⟨mem_image_of_mem _ hm,hx.resolve_left (not_not.mpr hm)⟩,add_sub_cancel_right _ _⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ ha,hm⟩)
  have he := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_image_le _))
  rw [card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hq h)] at he
  exact he.trans (Nat.le_add_left _ _)

end LocalSize

end ComplexGap

end Directions.Critical
