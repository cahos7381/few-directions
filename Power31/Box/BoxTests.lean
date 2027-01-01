/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.Occupancy.Basic
public import Lift30.Incidence.CapConic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Box

open Matrix MvPolynomial

/-! A single generic real specialization for finitely many algebraic tests. -/

variable {I σ : Type} {R : Type} [CommRing R]

theorem avoid (S : Finset (MvPolynomial σ ℝ)) :
    ∃ u : σ → ℝ, ∀ f ∈ S, eval u f = 0 → ∀ v : σ → ℝ, eval v f = 0 := by
  let T := S.erase 0
  let g := ∏ f ∈ T, f
  have hh : g ≠ 0 := prod_ne_zero_iff.mpr fun _ hf => (mem_erase.mp hf).1
  have hn : ∃ u : σ → ℝ, eval u g ≠ 0 := by
    by_contra! hc
    apply hh
    exact MvPolynomial.funext fun u => by rw [hc,map_zero]
  obtain ⟨u,hu⟩ := hn
  refine ⟨u,?_⟩
  intro f hf h v
  by_cases he : f = 0
  · rw [he,map_zero]
  unfold g at hu
  rw [map_prod] at hu
  exact (prod_ne_zero_iff.mp hu _ (mem_erase.mpr ⟨he,hf⟩) h).elim

def row (x y : R) : Fin 6 → R := ![x^2,x*y,y^2,x,y,1]

def table (S : Finset I) (x y : I → R) : Matrix (↥S) (Fin 6) R :=
  Matrix.of fun i => row (x i) (y i)

def test (S : Finset I) (x y : I → R) : R :=
  ((table S x y)ᵀ * table S x y).det

theorem test_eval (u : σ → ℝ) (S : Finset I) (x y : I → MvPolynomial σ ℝ) :
    eval u (test S x y) = test S (eval u ∘ x) (eval u ∘ y) := by
  have ht : (table S x y).map (eval u) = table S (eval u ∘ x) (eval u ∘ y) := by
    ext i j
    fin_cases j <;> simp [table,row]
  rw [test,test,RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,Matrix.transpose_map,ht]

theorem gram (S : Finset I) (x y : I → ℝ) :
    test S x y = 0 ↔ ∃ v : Fin 6 → ℝ, v ≠ 0 ∧ table S x y *ᵥ v = 0 := by
  rw [test,← Matrix.exists_mulVec_eq_zero_iff]
  have hk := Matrix.ker_mulVecLin_transpose_mul_self (table S x y)
  simp only [← Matrix.mulVecLin_apply,← LinearMap.mem_ker,hk]

theorem evaluate (x y : ℝ) (v : Fin 6 → ℝ) :
    row x y ⬝ᵥ v = v 0*x^2+v 1*x*y+v 2*y^2+v 3*x+v 4*y+v 5 := by
  simp [row,dotProduct,Fin.sum_univ_succ]
  ring

theorem test_iff (S : Finset I) (p : I → ℂ) :
    test S (fun i => (p i).re) (fun i => (p i).im) = 0 ↔ OnConic (S.image p) := by
  rw [gram]
  constructor
  · rintro ⟨v,hv,he⟩
    refine ⟨v 0,v 1,v 2,v 3,v 4,v 5,?_,?_⟩
    · by_contra! hn
      obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := hn
      apply hv
      funext i
      fin_cases i <;> assumption
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [← evaluate]
    exact congrFun he ⟨i,hi⟩
  rintro ⟨a,b,c,d,e,f,hn,h⟩
  refine ⟨![a,b,c,d,e,f],?_,?_⟩
  · intro hh
    apply hn.elim
    · exact fun h => h (congrFun hh 0)
    intro hh'
    rcases hh' with h|h|h|h|h
    · exact h (congrFun hh 1)
    · exact h (congrFun hh 2)
    · exact h (congrFun hh 3)
    · exact h (congrFun hh 4)
    exact h (congrFun hh 5)
  ext i
  change row (p i).re (p i).im ⬝ᵥ ![a,b,c,d,e,f] = 0
  rw [evaluate]
  exact h _ (mem_image_of_mem p i.property)

end Directions.BandGap.Lift.Box
