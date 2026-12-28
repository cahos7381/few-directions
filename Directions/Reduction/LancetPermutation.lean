module

public import Directions.Reduction.LancetSpecialize
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Polynomial degree of a determinant with affine bounds on entry degrees
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Lancet

open scoped Classical Matrix
open Wiring Jet Polynomial Plex
variable {P S A B : Finset ℂ} {x y t z : ℂ} {d : ℝ} {m n l k r : ℕ}

theorem permutation_degree (σ : Equiv.Perm (Fin l)) (k : ℕ) :
    (∑ i : Fin l, ((σ i).val + i.val + k)) = l*(l-1)+l*k := by
  have he : (∑ i : Fin l, i.val) * 2 = l * (l-1) := by
    rw [← sum_range_id_mul_two,← Fin.sum_univ_eq_sum_range (fun i : ℕ => i)]
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ (fun i : Fin l => i.val),
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← he]
  ring

theorem determinant_degree (T : Matrix (Fin l) (Fin l) ℂ[X]) (k : ℕ)
    (h : ∀ i j, (T i j).natDegree ≤ i.val + j.val + k) :
    T.det.natDegree ≤ l*(l-1)+l*k := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply natDegree_mul_le.trans
  rw [natDegree_intCast,zero_add,← permutation_degree σ k]
  exact (natDegree_prod_le ..).trans (sum_le_sum fun i _ => h (σ i) i)

/-- An arbitrary constant factor on each entry is harmless. -/
def table (P : Finset ℂ) (l : ℕ) (a : Fin l → Fin l → ℂ)
    (Z : Matrix (Fin l) (Fin l) ℂ) : Matrix (Fin l) (Fin l) ℂ[X] :=
  Matrix.of fun i j =>
    C (a i j) * (quotient P 3 (i.val+j.val)).map ofRealHom + C (Z i j)

theorem degree (hp : Regular P) (hn : 0 < P.card)
    (a : Fin l → Fin l → ℂ) (Z : Matrix (Fin l) (Fin l) ℂ) :
    (table P l a Z).det.natDegree ≤
      l*(l-1) + l*(2*(lines P).card + 3 - 3*P.card) := by
  apply determinant_degree
  intro i j
  rw [table,Matrix.of_apply]
  refine (natDegree_add_le ..).trans (max_le ?_ (by simp))
  apply (natDegree_C_mul_le ..).trans
  apply natDegree_map_le.trans
  have := cube_degree hp hn (i.val+j.val)
  omega

end Lancet

end Directions
