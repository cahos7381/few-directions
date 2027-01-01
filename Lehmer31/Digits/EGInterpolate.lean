/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Digits.EGVolume
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace MeasureGrowth

open Polynomial
open Boundary.Words
variable {q x y : ℝ} {H n i : ℕ}

namespace Alphabet
open Complex
variable {L : Type*} [Field L] [Algebra ℚ L] {a b α : L} {K m k : ℕ}

def place (σ : Fin m → (L →ₐ[ℚ] ℂ)) (a b : L) (i : Fin m) := σ i a + I*σ i b

def step (σ : Fin m → (L →ₐ[ℚ] ℂ)) (α : L) (i : Fin m) := σ i α

variable {σ : Fin m → (L →ₐ[ℚ] ℂ)}

theorem place_add (x y u v : L) (n : ℕ) (i : Fin m) :
    place σ (x+α^n*u) (y+α^n*v) i =
      place σ x y i + (step σ α i)^n * place σ u v i := by
  simp only [place,step,map_add,map_mul,map_pow]
  ring

theorem place_sum (c d : Fin m → ℤ) (i : Fin m) :
    place σ (∑ j : Fin m, α^(j:ℕ)*(c j:L)) (∑ j : Fin m, α^(j:ℕ)*(d j:L)) i =
      ∑ j : Fin m, (step σ α i)^(j:ℕ)*((c j:ℂ)+I*(d j:ℂ)) := by
  simp only [place,step,map_sum,map_mul,map_pow,map_intCast,Finset.mul_sum,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem rounded (z : ℂ) :
    ‖z - ((⌊z.re⌋:ℤ):ℂ) - I*((⌊z.im⌋:ℤ):ℂ)‖ ≤ 2 := by
  apply (norm_le_abs_re_add_abs_im _).trans
  simp only [sub_re,sub_im,mul_re,mul_im,I_re,I_im,intCast_re,intCast_im,
    zero_mul,mul_zero,one_mul,sub_zero,zero_add]
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _)),abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one z.re,Int.lt_floor_add_one z.im]

def widthSum (v : Fin m → ℂ) (i : Fin m) := ∑ j : Fin m, ‖(v i)^(j:ℕ)‖*2
def radius (v : Fin m → ℂ) := 1+∑ i : Fin m, widthSum v i

theorem width_nonnegative (v : Fin m → ℂ) (i : Fin m) : 0≤widthSum v i :=
  sum_nonneg (fun _ _ => by positivity)

theorem radius_pos (v : Fin m → ℂ) : 0<radius v :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => width_nonnegative _ _)

theorem width_lt (v : Fin m → ℂ) (i : Fin m) : widthSum v i<radius v :=
  lt_of_le_of_lt (single_le_sum (fun i _ => width_nonnegative v i) (mem_univ i))
    (lt_add_of_pos_left _ zero_lt_one)

theorem interpolate {v : Fin m → ℂ} (hv : Function.Injective v) (z : Fin m → ℂ) :
    ∃ u : Fin m → ℂ, ∀ i, (∑ j : Fin m, (v i)^(j:ℕ)*u j)=z i := by
  have hm := Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hm)
  obtain ⟨u,he⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu z
  refine ⟨u,fun i => ?_⟩
  simpa only [Matrix.mulVec,dotProduct,Matrix.vandermonde_apply] using congrFun he i

theorem approximate (hs : Function.Injective (step σ α)) (z : Fin m → ℂ) :
    ∃ K : ℕ, ∃ a∈box K α m, ∃ b∈box K α m, ∀ i,
      ‖z i-place σ a b i‖ < radius (step σ α) := by
  obtain ⟨u,hu⟩ := interpolate hs z
  let c := fun j => ⌊(u j).re⌋
  let d := fun j => ⌊(u j).im⌋
  let h := fun j => (c j).natAbs + (d j).natAbs
  let K := univ.sup h
  have hh (j : Fin m) : (c j).natAbs+(d j).natAbs ≤ K := le_sup (f:=h) (mem_univ j)
  refine ⟨K,_,box_sum c (fun j => mem_Icc.mpr (by have := hh j; omega)),_,
    box_sum d (fun j => mem_Icc.mpr (by have := hh j;omega)),?_⟩
  intro i
  rw [place_sum,←hu i,←sum_sub_distrib]
  apply lt_of_le_of_lt _ (width_lt _ i)
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [← mul_sub,norm_mul,←sub_sub]
  exact mul_le_mul_of_nonneg_left (rounded _) (norm_nonneg _)

end Alphabet

end MeasureGrowth


end Directions.Critical
