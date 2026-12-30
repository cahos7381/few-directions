module

public import Addenda.Angles.AngleFlatObstruction

/-!
# Dimension of the true equality kernel via the free slots of a completion
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleFlat

open scoped Classical
open AngleGrid AngleRay AngleSieve Matrix
variable {n m r d N M : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
  {p q z : Fin n → ℤ} {s : Finset (Fin n)} {i j : Fin n}
  {P : Finset (Fin n → ℤ)} {x y : Fin n → ℝ}
variable {i₁ i₂ i₃ i₄ : Fin (n+1)} {t : ℤ}
  {f g : Fin (n+1) → ℝ} {u v w : Fin (n+1) → ℤ}

def directions (P : Finset (Fin n → ℤ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | ∀ p∈P,up p ⬝ᵥ x=0}
  zero_mem' := fun _ _ => dotProduct_zero _
  add_mem' := fun hx hy p hp => by rw [dotProduct_add,hx p hp,hy p hp,add_zero]
  smul_mem' := fun r _ hx p hp => by rw [dotProduct_smul,hx p hp,smul_zero]

theorem full.unit (ha : full P A s) : IsUnit (extend A) := by
  rw [Matrix.isUnit_iff_isUnit_det,cast_det,isUnit_iff_ne_zero]
  exact_mod_cast ha.1.1

def readFree (P : Finset (Fin n → ℤ)) (A : Matrix (Fin n) (Fin n) ℤ) (s : Finset (Fin n)) :
    directions P →ₗ[ℝ] ({i : Fin n // i∉s} → ℝ) where
  toFun x i := up (A i) ⬝ᵥ x.val
  map_add' := by intros;ext i;exact dotProduct_add ..
  map_smul' := by intros;ext i;exact dotProduct_smul ..

theorem full.read_inj (ha : full P A s) : Function.Injective (readFree P A s) := by
  intro x y h
  apply Subtype.ext
  apply Matrix.mulVec_injective_of_isUnit ha.unit
  ext i
  change up (A i) ⬝ᵥ x.val=up (A i) ⬝ᵥ y.val
  by_cases hi : i∈s
  · exact (x.property _ (ha.1.2.1 _ hi)).trans (y.property _ (ha.1.2.1 _ hi)).symm
  exact congrFun h ⟨i,hi⟩

theorem full.read_surj (ha : full P A s) : Function.Surjective (readFree P A s) := by
  intro v
  let y (i : Fin n) : ℝ := if h : i∈s then 0 else v ⟨i,h⟩
  obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr ha.unit y
  have ht (i) : up (A i) ⬝ᵥ x=y i := congrFun hx i
  have he : x∈directions P := fun _ hp =>
    ha.detect (fun i hi => (ht i).trans (dite_eq_left hi)) hp
  refine ⟨⟨x,he⟩,?_⟩
  ext i
  exact (ht i).trans (dite_eq_right i.property)

theorem kernel_dimension (P : Finset (Fin n → ℤ)) :
    Module.finrank ℝ (directions P)=n-rank P := by
  obtain ⟨A,s,ha⟩ := complete P
  let e := LinearEquiv.ofBijective (readFree P A s) ⟨ha.read_inj,ha.read_surj⟩
  rw [e.finrank_eq,Module.finrank_pi,←ha.2]
  simp

end AngleFlat

end Directions
