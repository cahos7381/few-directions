module

public import Addenda.Angles.AngleGridBudget

/-!
# Selecting independent rows without a rank assumption on the input ordering
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleGrid

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}

def detects (B : Finset ι) (R : ι → Fin n → ℝ) :=
  ∀ x : Fin n → ℝ, x≠0 → ∃ j∈B,R j ⬝ᵥ x≠0

theorem replace_row (hd : detects B R)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det≠0) (i : Fin n) :
    ∃ j∈B,(M.updateRow i (R j)).det≠0 := by
  let v := Mᵀ.adjugate i
  have h (u : Fin n → ℝ) : (M.updateRow i u).det=u ⬝ᵥ v := by
    rw [←cramer_transpose_apply,cramer_eq_adjugate_mulVec,dotProduct_comm]
    rfl
  have hv : v≠0 := by
    intro he
    have ha := h (M i)
    rw [updateRow_eq_self,he,dotProduct_zero] at ha
    exact hM ha
  obtain ⟨j,hj,hz⟩ := hd v hv
  exact ⟨j,hj,by rw [h];exact hz⟩

theorem fill (hd : detects B R) (s : Finset (Fin n)) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, M.det≠0 ∧ ∀ i∈s,∃ j∈B,M i=R j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by rw [det_one];exact one_ne_zero,by simp⟩
  | @insert i s his ih =>
    obtain ⟨M,hM,hs⟩ := ih
    obtain ⟨j,hj,he⟩ := replace_row hd M hM i
    refine ⟨_,he,?_⟩
    intro k hk
    by_cases h : k=i
    · exact ⟨j,hj,by rw [h,updateRow_self]⟩
    rw [updateRow_ne h]
    exact hs k ((mem_insert.mp hk).resolve_left h)

theorem select (hd : detects B R) :
    ∃ f : Fin n → ι, (∀ i,f i∈B) ∧ (Matrix.of (fun i => R (f i))).det≠0 := by
  obtain ⟨M,hM,h⟩ := fill hd univ
  choose f hf hh using fun i => h i (mem_univ i)
  have he : Matrix.of (fun i => R (f i))=M := by
    ext i j
    exact congrFun (hh i).symm j
  exact ⟨f,hf,by rwa [he]⟩

end AngleGrid

end Directions
