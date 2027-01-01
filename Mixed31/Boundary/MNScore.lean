/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Boundary.MNVariation
public import Mixed31.Entropy.MixedBudget

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! Affine factors, Laurent monomials and the additive score. -/

open Real
open scoped Pointwise
variable {K : IntermediateField ℚ ℂ} {ρ σ : ℝ} {D c m : ℕ} {A B T : Finset ℂ}
  {u x y t a : ℂ} {S W : Set ℂ}
open Label (Grid mono unit corner)
variable {d r C L e H : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {U : Finset (Grid (d+1))}

def factors (u : ℂ) (q : Fin d → ℂ) : Fin (d+1) → ℂ := Fin.cons u q

def score (S : Set ℂ) (u : ℂ) (m : ℕ) (q : Fin d → ℂ) (v : Fin r → ℂ)
    (A : Finset ℂ) (n : Grid (d+1)) (x : ℂ) :=
  ∑ j, gain A S u m (mono (factors u q) n*v j) x

theorem score_nonneg (h : Cover K u ρ D c m T) (q : Fin d → ℂ) (v : Fin r → ℂ)
    (n : Grid (d+1)) (hx : x∈A) : 0≤score h.S u m q v A n x :=
  sum_nonneg fun _ _ => gain_nonneg h _ hx

theorem factor_ne (hu : u≠0) (hi : AlgebraicIndependent K q) (i : Fin (d+1)) :
    factors u q i≠0 := by
  cases i using Fin.cases with
  | zero => rw [factors,Fin.cons_zero];exact hu
  | succ i => rw [factors,Fin.cons_succ];exact (hi.transcendental i).ne_zero

theorem mono_nonzero (hu : u≠0) (hi : AlgebraicIndependent K q) (n : Grid (d+1)) :
    mono (factors u q) n≠0 :=
  prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (factor_ne hu hi i)

theorem mono_plus (hu : u≠0) (hi : AlgebraicIndependent K q) (n w : Grid (d+1)) :
    mono (factors u q) (n+w)=mono (factors u q) w*mono (factors u q) n := by
  rw [add_comm n]
  simp only [mono,Pi.add_apply,zpow_add₀ (factor_ne hu hi _),prod_mul_distrib]

theorem mono_split (u : ℂ) (q : Fin d → ℂ) (n : Grid (d+1)) :
    mono (factors u q) n = u^(n 0) * mono q (dropBase n) := by
  rw [mono,Fin.prod_univ_succ]
  simp only [factors,Fin.cons_zero,Fin.cons_succ,mono,dropBase]

theorem mono_fiber (u : ℂ) (q : Fin d → ℂ) {n : Grid (d+1)}
    {w : Grid d} (hw : dropBase n=w) (z : Grid (d+1)) (a : ℂ) :
    mono (factors u q) (n-z)*a =
      u^(n 0-z 0)*(mono q (w-dropBase z)*a) := by
  rw [mono_split,←hw,mul_assoc]
  rfl

end Directions.Critical.ComplexGap.Mixed.Neigh
