module

public import Addenda.Angles.AngleFlatTangent

/-!
# Positive dimension is equivalent to mobility, with a determinant-size primitive tangent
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

theorem tangent_moves (hf : AngleGrid.normalized 0 f) {φ : Form (Fin (n+1))}
    (hw : φ w=1) (ht : tangent 0 f w) (hl : AngleSieve.limited w b) : mobile 0 f := by
  obtain ⟨M,⟨z,hz⟩,_⟩ := initial 0 f
  have hu := buffered hz hz ht hl (h:=1) (m:=b) (by simp)
  by_contra hh
  have he := (same_rigid hf hh hz).trans (same_rigid hf hh hu).symm
  have eq := (fractions_cross hz.1 hu.1).mp he
  have hw' : w=0 := by
    ext i
    have h := eq i
    simp only [buffer,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_mul,
      Nat.cast_one] at h
    have hm : (M:ℤ)≠0 := by exact_mod_cast hz.1.ne'
    change w i=0
    apply (mul_eq_zero.mp (show (M:ℤ)*w i=0 from ?_)).resolve_left hm
    linarith
  rw [hw',map_zero] at hw
  exact zero_ne_one hw

theorem degrees_iff (hf : AngleGrid.normalized 0 f) : 0<degrees f ↔ mobile 0 f := by
  refine ⟨fun h => ?_,mobile_degrees hf⟩
  obtain ⟨_,_,hφ,ht,hl⟩ := bounded_tangent h
  exact tangent_moves hf hφ ht hl

theorem short_motion (hf : AngleGrid.normalized 0 f) (hm : mobile 0 f) :
    ∃ (w : Fin (n+1) → ℤ) (φ : Form (Fin (n+1))),
      φ w=1 ∧ tangent 0 f w ∧ AngleSieve.limited w (2^n) := by
  have hd := mobile_degrees hf hm
  obtain ⟨w,φ,hφ,ht,hl⟩ := bounded_tangent hd
  have he := degrees_rank f
  refine ⟨w,φ,hφ,ht,fun i j k l => (hl i j k l).trans ?_⟩
  exact_mod_cast Nat.pow_le_pow_right (by decide : 2>0)
    (show rank (normals f)+1≤n by omega)

end AngleFlat

end Directions
