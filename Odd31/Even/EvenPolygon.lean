/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenMarks

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace FamilyKey

variable {s : ℕ}

theorem polygon_marks (hs : 2≤s) :
    MarkList (insert 0 (roots (2*s))) {0,1} := by
  have hp : 0<2*s := by omega
  have h₁ : (1:ℂ) ∈ roots (2*s) := by rw [mem_roots hp,one_pow]
  refine mark_join (polygon s hs).balanced (singleton_subset_iff.mpr
    (mem_insert_of_mem h₁)) ?_ ?_
  · intro x hx hn
    have hx' := (mem_insert.mp hx).resolve_left hn
    let F := changeAxes x.re (-x.im) x.im x.re 0 0 (by
      have hne : x.re ≠ 0 ∨ x.im ≠ 0 := by
        by_contra! hh
        exact hn (Complex.ext hh.1 hh.2)
      rcases hne with hh|hh <;> nlinarith [sq_pos_of_ne_zero hh,sq_nonneg x.re,sq_nonneg x.im])
    have hf (z : ℂ) : F z=x*z := by apply Complex.ext <;> simp [F] <;> ring
    refine ⟨1,mem_singleton_self _,Eq.symm (pointOrbit_eq.mpr ⟨F,?_,by rw [hf,mul_one]⟩)⟩
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      rw [hf]
      rcases mem_insert.mp hw with rfl|hw
      · rw [mul_zero]
        exact mem_insert_self _ _
      exact mem_insert_of_mem (mul_mem_roots hp hx' hw)
    rw [card_image_of_injective _ F.injective]
  exact fun _ _ _ hx _ hy _ => (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm

theorem polygon_orbits (hs : 2≤s) : orbitCount (insert 0 (roots (2*s))) = 2 := by
  rw [(polygon_marks hs).count]
  simp

end FamilyKey

end Directions.Critical
