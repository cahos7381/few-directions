/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.LowOverBasic
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Arithmetic

namespace ShortAsym

variable (K : IntermediateField ℚ ℝ)

theorem over0 : Over K (triangle 2) := over_triangle.mpr (by norm_num)

theorem over1 : Over K (triangle g) ↔ Real.sqrt 5 ∈ K :=
  over_triangle.trans g_mem_iff

theorem over2 : Over K (spike r) ↔ Real.sqrt 2 ∈ K := over_spike

theorem over3 : Over K (pentagram g) ↔ Real.sqrt 5 ∈ K :=
  over_pentagram.trans g_mem_iff

theorem over4 : Over K (Tripod.shape g g) ↔ Real.sqrt 5 ∈ K :=
  over_tripod.trans (and_self_iff.trans g_mem_iff)

theorem over5 : Over K (Tripod.shape (h*h) h) ↔ h ∈ K :=
  over_tripod.trans ⟨And.right,fun hh => ⟨K.mul_mem hh hh,hh⟩⟩

theorem over6 : Over K (Tripod.shape (k+k) k) ↔ Real.sqrt 3 ∈ K :=
  (over_tripod.trans ⟨And.right,fun hk => ⟨K.add_mem hk hk,hk⟩⟩).trans k_mem_iff

end ShortAsym

open ShortAsym

/-- The field conditions, in the order of the seven asymmetric representatives. -/
theorem asymmetric_over (K : IntermediateField ℚ ℝ) :
    Over K (triangle 2) ∧
    (Over K (triangle g) ↔ Real.sqrt 5 ∈ K) ∧
    (Over K (spike r) ↔ Real.sqrt 2 ∈ K) ∧
    (Over K (pentagram g) ↔ Real.sqrt 5 ∈ K) ∧
    (Over K (Tripod.shape g g) ↔ Real.sqrt 5 ∈ K) ∧
    (Over K (Tripod.shape (h*h) h) ↔ h ∈ K) ∧
    (Over K (Tripod.shape (k+k) k) ↔ Real.sqrt 3 ∈ K) :=
  ⟨over0 K,over1 K,over2 K,over3 K,over4 K,over5 K,over6 K⟩

private theorem prime_out {p : ℕ} (hp : p.Prime) :
    Real.sqrt p ∉ (⊥ : IntermediateField ℚ ℝ) :=
  fun hh => hp.irrational_sqrt (IntermediateField.mem_bot.mp hh)

theorem rational_asymmetric_iff {P : Finset ℂ} (hP : P ∈ asymmetric) :
    Over (⊥ : IntermediateField ℚ ℝ) P ↔ P = triangle 2 := by
  refine ⟨?_,fun he => he.symm ▸ over0 _⟩
  have h₂ : Real.sqrt 2 ∉ (⊥ : IntermediateField ℚ ℝ) := by
    simpa using prime_out (p:=2) (by decide)
  have h₃ : Real.sqrt 3 ∉ (⊥ : IntermediateField ℚ ℝ) := by
    simpa using prime_out (p:=3) (by decide)
  have h₅ : Real.sqrt 5 ∉ (⊥ : IntermediateField ℚ ℝ) := by
    simpa using prime_out (p:=5) (by decide)
  intro ho
  simp only [asymmetric,List.mem_cons,List.not_mem_nil,or_false] at hP
  rcases hP with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact (h₅ ((over1 _).mp ho)).elim
  · exact (h₂ ((over2 _).mp ho)).elim
  · exact (h₅ ((over3 _).mp ho)).elim
  · exact (h₅ ((over4 _).mp ho)).elim
  · exact (h_notMem_bot ((over5 _).mp ho)).elim
  exact (h₃ ((over6 _).mp ho)).elim

end Directions.Critical
