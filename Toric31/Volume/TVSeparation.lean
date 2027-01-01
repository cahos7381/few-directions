/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.ToricSpike

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Module
open scoped Pointwise Topology

variable {d n m k : ℕ} {B : Finset (Grid d)}
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {A S T : Finset V} {x y v : V} {f h : V →ₗ[ℚ] ℚ}

/-- A rational linear functional specified on a point outside a subspace. -/
theorem split (U : Submodule ℚ V) (hx : x∉U) :
    ∃ g : V →ₗ[ℚ] ℚ, g x = 1 ∧ ∀ y∈U,g y=0 := by
  obtain ⟨g,hg,hu⟩ := U.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨(g x)⁻¹ • g,by simp [hg],?_⟩
  intro y hy
  have he : g y ∈ U.map g := ⟨y,hy,rfl⟩
  rw [hu,Submodule.mem_bot] at he
  simp [he]

theorem avoid (h : 0∉S) : ∃ g : V →ₗ[ℚ] ℚ, ∀ x∈S,g x≠0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x S hx ih =>
    have hx0 : x≠0 := by rintro rfl;exact h (mem_insert_self ..)
    obtain ⟨g,hg⟩ := ih (fun h0 => h (mem_insert_of_mem h0))
    obtain ⟨f,hf,_⟩ := split ⊥ (by simpa using hx0)
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
      ((insert x S).image (fun y => -g y / f y))
    refine ⟨g+t • f,?_⟩
    intro y hy he
    change g y + t*f y = 0 at he
    by_cases hy0 : f y=0
    · rw [hy0,mul_zero,add_zero] at he
      rcases mem_insert.mp hy with rfl|hy
      · exact one_ne_zero (hf.symm.trans hy0)
      exact hg _ hy he
    apply ht
    exact mem_image.mpr ⟨y,hy,(div_eq_iff hy0).mpr (by linarith)⟩

theorem separate (S : Finset V) :
    ∃ f : V →ₗ[ℚ] ℚ, Set.InjOn f S := by
  obtain ⟨f,hf⟩ := avoid (notMem_erase 0 (S-S))
  refine ⟨f,?_⟩
  intro x hx y hy he
  by_contra h
  exact hf (x-y) (mem_erase.mpr ⟨sub_ne_zero.mpr h,Finset.sub_mem_sub hx hy⟩)
    (by rw [map_sub,he,sub_self])

end Toric.Volume

end ComplexGap


end Directions.Critical
