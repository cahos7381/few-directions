module

public import Addenda.Angles.AngleFlatFlexible

/-!
# Bounding the comparison rank by the number of retained dyadic coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleFlat

open scoped Classical
open AngleGrid AngleRay AngleSieve Matrix
variable {n m r d b N M : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
  {p q z : Fin n → ℤ} {s : Finset (Fin n)} {i j : Fin n}
  {P : Finset (Fin n → ℤ)} {x y : Fin n → ℝ}
variable {i₁ i₂ i₃ i₄ : Fin (n+1)} {t : ℤ}
  {f g : Fin (n+1) → ℝ} {u v w : Fin (n+1) → ℤ}

theorem skip.normal (hs : skip s f) (hf : f 0=0) (hp : p∈normals f)
    (hi : i∈s) : p i=0 := by
  have ha : p∈possible n := (mem_filter.mp hp).1
  obtain ⟨j,k,l,r,t,ht,he,rfl⟩ := (mem_filter.mp hp).2
  exact hs _ ha (-t) (by rwa [abs_neg]) (by rw [coeff_real hf,Int.cast_neg];linarith) i hi

theorem det_match (ha : A.det≠0) : ∃ σ : Equiv.Perm (Fin n), ∀ i,A i (σ i)≠0 := by
  rw [Matrix.det_apply'] at ha
  obtain ⟨σ,_,hs⟩ := exists_ne_zero_of_sum_ne_zero ha
  have hh := prod_ne_zero_iff.mp (right_ne_zero_of_mul hs)
  exact ⟨σ.symm,fun i => by simpa using hh (σ.symm i) (mem_univ _)⟩

def free (n r : ℕ) := univ.filter fun i : Fin n => r ≤ i.val

theorem small_rank (hs : skip (free n r) f) (hf : f 0=0) : rank (normals f)≤r := by
  obtain ⟨A,s,ha⟩ := complete (normals f)
  obtain ⟨σ,hσ⟩ := det_match ha.1.1
  rw [←ha.2]
  apply le_trans _ (card_range r).le
  apply card_le_card_of_injOn (fun i => (σ i).val)
  · intro i hi
    apply mem_range.mpr
    by_contra! h
    exact hσ i (hs.normal hf (ha.1.2.1 i hi) (mem_filter.mpr ⟨mem_univ _,h⟩))
  intro i _ j _ h
  exact σ.injective (Fin.ext h)

def chainStart (r : ℕ) (f : Fin (n+1) → ℝ) := ∀ i : Fin (n+1), i.val≤r → f i=ladder i

theorem reached (n r : ℕ) :
    ∃ f : Fin (n+1) → ℝ, AngleGrid.normalized 0 f ∧ Function.Injective f ∧
      AngleFlat.chainStart r f ∧ rank (normals f)≤r := by
  obtain ⟨f,hf,hg,hs,he⟩ := chosen (free n r)
  refine ⟨f,hf,hg,?_,small_rank hs hf.1⟩
  intro i hi
  cases i using Fin.cases with
  | zero => rw [hf.1,ladder_zero]
  | succ j =>
    rw [Fin.val_succ] at hi
    exact he j (by simp [free];omega)

end AngleFlat

end Directions
