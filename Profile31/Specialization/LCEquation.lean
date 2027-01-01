/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Specialization.LCVariables

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Equation

/-! All specializations factor through one primitive equation.
A relation supported on a strict subset must vanish identically. -/

open MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin
variable {d : ℕ} {q : Fin d → ℂ} {u : ℂ}

theorem no_smaller {σ : Type} {P Q : MvPolynomial σ ℚ} (hs : Q.support ⊂ P.support)
    (hd : P∣Q) : Q=0 := by
  obtain ⟨G,rfl⟩ := hd
  by_contra hh
  obtain ⟨hp,hg⟩ := mul_ne_zero_iff.mp hh
  have ht := totalDegree_le_of_support_subset hs.1
  rw [totalDegree_mul_of_isDomain hp hg] at ht
  have hc := (totalDegree_eq_zero_iff_eq_C (p:=G)).mp (by omega)
  have hn : G.coeff 0 ≠ 0 := by
    intro he
    apply hg
    exact hc.trans (by rw [he,map_zero])
  have he : (P*G).support = P.support := by
    rw [hc,mul_comm,←smul_eq_C_mul]
    exact support_smul_eq hn _
  exact hs.2 (le_of_eq he.symm)

theorem principal (hq : AlgebraicIndependent ℚ q) (hu : IsAlgebraic (BaseField q) u) :
    ∃ P, Principal q u P := by
  let R := MvPolynomial (Fin d) ℚ
  let K := BaseField q
  let : NormalizedGCDMonoid R := Classical.choice inferInstance
  let : Algebra R K := (inc hq).toAlgebra
  have : IsFractionRing R K := IsFractionRing.of_ringEquiv_left hq.aevalEquiv.toRingEquiv
    (fun _ => rfl)
  obtain ⟨f,hf,hn,hd⟩ := primitive_over R K hu
  let E := optionEquivLeft ℚ (Fin d)
  let P := E.symm f
  have hpe : optionEquivLeft ℚ (Fin d) P = f := E.apply_symm_apply _
  have hdv (Q : MvPolynomial (Option (Fin d)) ℚ)
      (hv : aeval (fun i : Option (Fin d) => i.elim u q) Q = 0) : P∣Q := by
    rw [←eval_equation hq] at hv
    have hh := hd (E Q) hv
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd E.symm hh
  refine ⟨P,?_,?_,?_,fun _ hs he => no_smaller hs (hdv _ he)⟩
  · rw [←eval_equation hq,hpe]
    exact hf
  · rw [←eval_equation hq,differentiate,hpe,←Polynomial.derivative_map]
    exact hn
  intro w z hz Q he
  obtain ⟨G,rfl⟩ := hdv Q he
  rw [map_mul,hz,zero_mul]

end Equation

end ComplexGap

end Directions.Critical
