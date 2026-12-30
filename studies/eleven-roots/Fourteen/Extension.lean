/-
Few Directions Project. Apache-2.0.
Adapted for the standalone proof of the fourteen-point theorem.
-/
module

public import Fourteen.Base

/-!
# Extending a cyclotomic embedding to an automorphism
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Fourteen.Extension

open scoped Classical

variable {z w : ℂ}

open Cardinal

theorem complex_large : ℵ₀ < #ℂ := mk_complex ▸ aleph0_lt_continuum

open Cardinal IntermediateField

theorem countable_poly : Countable (Polynomial ℚ) := by
  let g (p : Polynomial ℚ) := p.support.image (fun i => (i,p.coeff i))
  suffices h : Function.Injective g by exact h.countable
  have key (p q : Polynomial ℚ) (he : g p = g q) (i : ℕ) (hi : p.coeff i ≠ 0) :
      p.coeff i = q.coeff i := by
    have hm : (i,p.coeff i) ∈ g q := by
      rw [←he]
      exact mem_image_of_mem _ (Polynomial.mem_support_iff.mpr hi)
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    obtain ⟨rfl,hc⟩ := Prod.mk.inj hj
    exact hc.symm
  intro p q he
  ext i
  by_cases hp : p.coeff i = 0
  · by_cases hq : q.coeff i = 0
    · exact hp.trans hq.symm
    exact (key q p he.symm i hq).symm
  exact key p q he i hp

theorem countable_simple (z : ℂ) : Countable ℚ⟮z⟯ := by
  have := countable_poly
  have hh : Set.Countable (ℚ⟮z⟯ : Set ℂ) := by
    apply Set.Countable.mono _ (Set.countable_range (fun rs : Polynomial ℚ × Polynomial ℚ =>
      Polynomial.aeval z rs.1 / Polynomial.aeval z rs.2))
    intro x hx
    obtain ⟨r,s,he⟩ := (mem_adjoin_simple_iff ℚ x).mp hx
    exact ⟨(r,s),he.symm⟩
  exact Set.countable_coe_iff.mpr hh

theorem extend (hz : IsAlgebraic ℚ z) (he : minpoly ℚ z = minpoly ℚ w) :
    ∃ σ : ℂ ≃+* ℂ, σ z = w := by
  let K := ℚ⟮z⟯
  let L := ℚ⟮w⟯
  have : Countable K := countable_simple z
  have : Countable L := countable_simple w
  let f : K ≃ₐ[ℚ] L := minpoly.algEquiv hz he
  let a : K := AdjoinSimple.gen ℚ z
  have hf : f a = AdjoinSimple.gen ℚ w := minpoly.algEquiv_apply hz he
  obtain ⟨S,hS⟩ := exists_isTranscendenceBasis K ℂ
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis L ℂ
  have h₁ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
    hS mk_le_aleph0 complex_large
  have h₂ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
    hT mk_le_aleph0 complex_large
  obtain ⟨e⟩ := Cardinal.eq.mp (h₁.symm.trans h₂)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hS
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hT
  let g := ((hS.1.aevalEquiv.symm.toRingEquiv.trans
    (MvPolynomial.mapEquiv S f.toRingEquiv)).trans
    (MvPolynomial.renameEquiv L e).toRingEquiv).trans hT.1.aevalEquiv.toRingEquiv
  let b := hS.1.aevalEquiv (MvPolynomial.C a)
  have hb : algebraMap (Algebra.adjoin K (Set.range (Subtype.val : S → ℂ))) ℂ b = z := by
    change (hS.1.aevalEquiv (MvPolynomial.C a) : ℂ) = _
    rw [hS.1.aevalEquiv_apply_coe,MvPolynomial.aeval_C]
    rfl
  have hc : g b = hT.1.aevalEquiv (MvPolynomial.C (f a)) := by
    simp only [g,b,RingEquiv.trans_apply,AlgEquiv.coe_toRingEquiv,
      AlgEquiv.symm_apply_apply,MvPolynomial.mapEquiv_apply,MvPolynomial.map_C,
      MvPolynomial.renameEquiv_apply,MvPolynomial.rename_C]
    rfl
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ g,?_⟩
  rw [←hb,IsAlgClosure.equivOfEquiv_algebraMap]
  change (g b : ℂ) = _
  rw [hc,hT.1.aevalEquiv_apply_coe,MvPolynomial.aeval_C,hf]
  rfl

end Fourteen.Extension
