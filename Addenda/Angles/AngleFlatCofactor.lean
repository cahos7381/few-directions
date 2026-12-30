module

public import Addenda.Angles.AngleFlatDegrees

/-!
# A small integral vector for each free dimension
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

def push (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Fin n → ℤ := A.adjugateᵀ i

theorem push_dot (A : Matrix (Fin n) (Fin n) ℤ) (p : Fin n → ℤ) (i : Fin n) :
    p ⬝ᵥ push A i=(A.updateRow i p).det := by
  rw [←cramer_transpose_apply,cramer_eq_adjugate_mulVec,←adjugate_transpose,dotProduct_comm]
  rfl

theorem push_ne (ha : A.det≠0) (i : Fin n) : push A i≠0 := by
  intro he
  have h := push_dot A (A i) i
  rw [he,dotProduct_zero,updateRow_eq_self] at h
  exact ha h.symm

theorem push_in (ha : full P A s) (hi : i∉s) :
    up (push A i)∈directions P := by
  intro p hp
  rw [dot_up,push_dot,ha.outside hi hp,Int.cast_zero]

theorem push_edge (ha : full P A s) (hb : ∀ p∈P,band p) (hi : i∉s)
    (hp : edge p) : |p ⬝ᵥ push A i|≤(2:ℤ)^rank P := by
  rw [push_dot,←ha.2]
  apply mixed_det
  · intro j hj
    rw [updateRow_ne (show j≠i from fun e => hi (e ▸ hj))]
    exact hb _ (ha.1.2.1 _ hj)
  intro j hj
  by_cases h : j=i
  · rw [h,updateRow_self];exact hp
  rw [updateRow_ne h]
  exact ha.1.2.2 _ hj

theorem push_band (ha : full P A s) (hb : ∀ p∈P,band p) (hi : i∉s)
    (hp : band p) : |p ⬝ᵥ push A i|≤(2:ℤ)^(rank P+1) := by
  obtain ⟨q,r,hq,hr,rfl⟩ := hp
  rw [add_dotProduct,pow_succ,mul_two]
  exact (abs_add_le ..).trans (add_le_add (push_edge ha hb hi hq) (push_edge ha hb hi hr))

theorem missing (ha : full (normals f) A s) (hf : 0<degrees f) : ∃ i,i∉s := by
  by_contra! h
  have he : s=univ := eq_univ_of_forall h
  have hh := ha.2
  rw [he,card_univ,Fintype.card_fin] at hh
  rw [degrees_eq,←hh] at hf
  omega

end AngleFlat

end Directions
