module

public import Directions.Occupancy.PolarBound
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Cyclotomic transport for equations with arbitrary complex coefficients

A linear functional over a cyclotomic field suffices. No compatibility
between an extension of a field automorphism and conjugation is used.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Torsion

open IntermediateField

variable {h e : ℕ} {z : ℂ}

theorem transport (hh : 0 < h) (he : e.Coprime h) (hz : z ≠ 0) :
    ∃ f : ℂ →+ ℂ, f z = 1 ∧ ∀ x ∈ roots h, ∀ c : ℂ, f (x*c) = x^e * f c := by
  let : NeZero h := ⟨hh.ne'⟩
  have hg := Apex.edge_root hh
  have hw : IsAlgebraic ℚ (Apex.edge h) :=
    IsAlgebraic.of_pow hh (by rw [hg.pow_eq_one];exact isAlgebraic_one)
  have hm : minpoly ℚ (Apex.edge h) = minpoly ℚ (Apex.edge h ^ e) :=
    (Polynomial.cyclotomic_eq_minpoly_rat hg hh).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat (hg.pow_of_coprime e he) hh)
  let K := ℚ⟮Apex.edge h⟯
  let L := ℚ⟮Apex.edge h ^ e⟯
  let σ : K ≃ₐ[ℚ] L := minpoly.algEquiv hw hm
  let w : K := AdjoinSimple.gen ℚ (Apex.edge h)
  have hσ : σ w = AdjoinSimple.gen ℚ (Apex.edge h ^ e) := minpoly.algEquiv_apply hw hm
  obtain ⟨π,hπ⟩ := Module.Projective.exists_dual_eq_one K hz
  let f : ℂ →+ ℂ := (algebraMap L ℂ).toAddMonoidHom.comp
    (σ.toAlgHom.toRingHom.toAddMonoidHom.comp π.toAddMonoidHom)
  have hf (c : ℂ) : f c = algebraMap L ℂ (σ (π c)) := rfl
  refine ⟨f,by rw [hf,hπ,map_one,map_one],?_⟩
  intro x hx c
  obtain ⟨k,_,rfl⟩ := hg.eq_pow_of_pow_eq_one ((mem_roots hh).mp hx)
  rw [hf,hf,show Apex.edge h ^ k * c = w^k • c by
    rw [Algebra.smul_def,map_pow];rfl,map_smul,smul_eq_mul,map_mul,map_pow,hσ,
    map_mul,map_pow,AdjoinSimple.algebraMap_gen,←pow_mul,mul_comm e k,pow_mul]

end Torsion

end Directions
