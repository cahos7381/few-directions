module

public import Directions.Conic.JetPair

/-!
# Affine factors and bounded divided differences
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

def coherent (P : Finset ℂ) (W : ℂ → ℝ[X]) :=
  ∀ x∈P,∀ y∈P,x≠y →
    (W x).eval (slope x y)=(W y).eval (slope x y)

theorem squares (hp : Regular P) : coherent P (fun x => weight P x ^ 2) := by
  intro x hx y hy he
  rw [eval_pow,eval_pow,opposite hp hx hy he rfl,neg_sq]

theorem difference (hx : x.re≠y.re) (ha : F.natDegree≤k+1)
    (hb : G.natDegree≤k+1) (he : F.eval (slope x y)=G.eval (slope x y)) :
    ∃ H : ℝ[X], H.natDegree≤k ∧ F-G = (track x-track y)*H := by
  have hd : X-C (slope x y) ∣ F-G :=
    dvd_iff_isRoot.mpr (show (F-G).eval (slope x y) = 0 by rw [eval_sub,he,sub_self])
  obtain ⟨B,hB⟩ := hd
  have hu : B.natDegree≤k := by
    by_cases h : B=0
    · simp [h]
    have hh : (F-G).natDegree≤k+1 := (natDegree_sub_le ..).trans (max_le ha hb)
    rw [hB,natDegree_mul (X_sub_C_ne_zero _) h,natDegree_X_sub_C] at hh
    omega
  refine ⟨C (x.re-y.re)⁻¹*B,natDegree_mul_le.trans (by simpa using hu),?_⟩
  rw [track_sub hx,mul_mul_mul_comm,←C_mul,mul_inv_cancel₀ (sub_ne_zero.mpr hx),
    map_one,one_mul,hB]

theorem subset_regular (hp : Regular P) (hs : A⊆P) : Regular A :=
  ⟨hp.gen.mono hs,hp.sep.mono (show (↑A:Set ℂ)⊆↑P from hs)⟩

end Jet

end Directions
