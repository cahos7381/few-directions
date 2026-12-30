module

public import Addenda.Angles.AngleGridCramer

/-!
# Transfer every equality and strict sign in a finite homogeneous system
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

variable {D : Finset (Fin n → ℤ)}

def activeRows (D : Finset (Fin n → ℤ)) (x : Fin n → ℝ) :=
  D.filter fun r => 0≤up r ⬝ᵥ x

def unitCost (x : Fin n → ℝ) (r : Fin n → ℤ) : ℤ :=
  if up r ⬝ᵥ x=0 then 0 else 1

theorem scale_input (x : Fin n → ℝ) (D : Finset (Fin n → ℤ)) :
    ∃ y, satisfies (activeRows D x) up (fun i => (unitCost x i:ℝ)) y := by
  let H := D.filter fun r => 0 < up r ⬝ᵥ x
  have hp (i) (hi : i∈activeRows D x) : 0≤up i ⬝ᵥ x := (mem_filter.mp hi).2
  rcases H.eq_empty_or_nonempty with he|he
  · refine ⟨x,?_⟩
    intro i hi
    have hs : up i ⬝ᵥ x=0 := (hp i hi).eq_or_lt.elim Eq.symm (fun h =>
      False.elim ((notMem_empty i) (he ▸ mem_filter.mpr ⟨(mem_filter.mp hi).1,h⟩ : i∈(∅ : Finset _))))
    simp [unitCost,hs]
  obtain ⟨j,hj,hm⟩ := H.exists_min_image (fun i => up i ⬝ᵥ x) he
  have hj' := (mem_filter.mp hj).2
  refine ⟨(up j ⬝ᵥ x)⁻¹ • x,?_⟩
  intro i hi
  dsimp only
  rw [dotProduct_smul,smul_eq_mul,unitCost]
  split_ifs with hz
  · simp [hz]
  have hh := hm i (mem_filter.mpr ⟨(mem_filter.mp hi).1,lt_of_le_of_ne (hp _ hi) (Ne.symm hz)⟩)
  rw [Int.cast_one,inv_mul_eq_div,le_div_iff₀ hj',one_mul]
  exact hh

theorem up_neg (u : Fin n → ℤ) : up (-u)= -up u := by ext; simp [up]

theorem sign_needed (hy : satisfies (activeRows D x) up (fun i => (unitCost x i:ℝ)) y)
    (hu : u∈D) :
    (0≤up u ⬝ᵥ x → 0≤up u ⬝ᵥ y) ∧ (0 < up u ⬝ᵥ x → 0 < up u ⬝ᵥ y) := by
  constructor
  · intro h
    have hh := hy u (mem_filter.mpr ⟨hu,h⟩)
    exact le_trans (by dsimp only [unitCost];split_ifs <;> norm_num) hh
  intro h
  have hh := hy u (mem_filter.mpr ⟨hu,h.le⟩)
  dsimp only at hh
  rw [unitCost,ite_eq_right h.ne',Int.cast_one] at hh
  exact zero_lt_one.trans_le hh

theorem keeps_sign (hy : satisfies (activeRows D x) up (fun i => (unitCost x i:ℝ)) y)
    (hu : u∈D) (hn : -u∈D) :
    (0≤up u ⬝ᵥ x ↔ 0≤up u ⬝ᵥ y) := by
  refine ⟨(sign_needed hy hu).1,?_⟩
  intro h
  have hh := (sign_needed hy hn).2
  rw [up_neg,neg_dotProduct,neg_dotProduct] at hh
  exact le_of_not_gt fun h' => (hh (by linarith)).not_ge (by linarith)

theorem up_single (i : Fin n) : up (Pi.single i (1:ℤ))=Pi.single i 1 := by
  ext j;by_cases h : j=i <;> simp [up,h]

theorem positive_axes (x : Fin n → ℝ) (D : Finset (Fin n → ℤ))
    (ha : ∀ i,Pi.single i 1∈D) (hn : ∀ i,-Pi.single i 1∈D) :
    detects (activeRows D x) up := by
  intro z hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  change z i≠0 at hi
  rcases le_total 0 (x i) with h|h
  · exact ⟨_,mem_filter.mpr ⟨ha i,by rw [up_single,single_dotProduct,one_mul];exact h⟩,
      by rw [up_single,single_dotProduct,one_mul];exact hi⟩
  exact ⟨_,mem_filter.mpr ⟨hn i,by rw [up_neg,neg_dotProduct,up_single,single_dotProduct,one_mul];linarith⟩,
    by rw [up_neg,neg_dotProduct,up_single,single_dotProduct,one_mul];exact neg_ne_zero.mpr hi⟩

end AngleGrid

end Directions
