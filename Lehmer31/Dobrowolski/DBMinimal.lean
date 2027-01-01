/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Dobrowolski.DBSelect

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap.Dob

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {ι : Type*} {q x y z : ℂ} {n m i j : ℕ}

variable {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
variable {α β : L} {p k T : ℕ}

omit [Algebra ℚ L] [FiniteDimensional ℚ L] in
theorem integral_eval (hi : IsIntegral ℤ α) (f : ℤ[X]) :
    IsIntegral ℤ (aeval α f) :=
  .of_mem_of_fg _ hi.fg_adjoin_singleton _ (aeval_mem_adjoin_singleton ℤ α)

omit [Algebra ℚ L] [FiniteDimensional ℚ L] in
/-- The integer polynomial `f(X^p)-f(X)^p` vanishes modulo a prime `p`.
Evaluating at an integral root therefore gives a factor `p` in the
ring of algebraic integers. -/
theorem frobenius_factor (hi : IsIntegral ℤ α) (hp : Nat.Prime p) :
    ∃ β : L, IsIntegral ℤ β ∧ aeval (α^p) (minpoly ℤ α) = (p:L) * β := by
  let f := minpoly ℤ α
  let : Fact p.Prime := ⟨hp⟩
  have hm : (expand ℤ p f-f^p).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub,map_expand,ZMod.expand_card,Polynomial.map_pow,sub_self]
  have hd : C (p:ℤ) ∣ expand ℤ p f-f^p := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have hh := congrArg (fun g : (ZMod p)[X] => g.coeff i) hm
    rw [coeff_map,coeff_zero] at hh
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
  obtain ⟨g,hg⟩ := hd
  refine ⟨aeval α g,integral_eval hi _,?_⟩
  have hh := congrArg (aeval α) hg
  rw [map_sub,expand_eq_comp_X_pow,aeval_comp,map_pow,aeval_X,map_pow,
    minpoly.aeval,zero_pow hp.ne_zero,sub_zero,map_mul,aeval_C,map_natCast] at hh
  exact hh

theorem Good.factorization (hn : Good α n) (hi : IsIntegral ℤ α) :
    (minpoly ℤ (α^n)).map (algebraMap ℤ ℂ) =
      ∏ σ : L →ₐ[ℚ] ℂ, (X - C (σ (α^n))) := by
  let pb := hn.basis
  let f := fun x : ℂ => X-C x
  let e : (L →ₐ[ℚ] ℂ) ≃ {z // z ∈ (minpoly ℚ pb.gen).aroots ℂ} := pb.liftEquiv'
  have hh : ((minpoly ℚ pb.gen).aroots ℂ).Nodup :=
    nodup_roots (.map (IsSeparable.of_integral ℚ _))
  have h : (∏ σ : L →ₐ[ℚ] ℂ, f (σ pb.gen)) =
      (((minpoly ℚ pb.gen).aroots ℂ).map f).prod := by
    rw [Fintype.prod_equiv e (fun σ => f (σ pb.gen)) (fun z => f z.val)
      (by intro σ;simp [e,PowerBasis.liftEquiv'_apply_coe])]
    rw [Finset.prod_mem_multiset _ _ f (fun _ => rfl),Finset.prod_eq_multiset_prod,
      Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hh]
  rw [show pb.gen=α^n from hn.gen,aroots_def,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hi.pow n),
    Polynomial.map_map,←IsScalarTower.algebraMap_eq ℤ ℚ ℂ] at h
  exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic
    ((minpoly.monic (hi.pow n)).map (algebraMap ℤ ℂ))).trans h.symm

omit [FiniteDimensional ℚ L] in
private theorem eval_emb (σ : L →ₐ[ℚ] ℂ) (β : L) (f : ℤ[X]) :
    σ (aeval β f) = eval (σ β) (f.map (algebraMap ℤ ℂ)) := by
  rw [eval_map,←aeval_def]
  exact (aeval_algHom_apply (σ.restrictScalars ℤ) β f).symm

theorem Good.evaluate (hn : Good α n) (hi : IsIntegral ℤ α)
    (σ : L →ₐ[ℚ] ℂ) (β : L) :
    σ (aeval β (minpoly ℤ (α^n))) =
      ∏ τ : L →ₐ[ℚ] ℂ, (σ β-τ (α^n)) := by
  rw [eval_emb,hn.factorization hi,eval_prod]
  simp only [eval_sub,eval_X,eval_C]

theorem Good.derive (hn : Good α n) (hi : IsIntegral ℤ α)
    (σ : L →ₐ[ℚ] ℂ) :
    σ (aeval (α^n) (derivative (minpoly ℤ (α^n)))) =
      ∏ τ∈univ.erase σ, (σ (α^n)-τ (α^n)) := by
  rw [eval_emb,←derivative_map,hn.factorization hi,
    ←mul_prod_erase _ (fun τ : L →ₐ[ℚ] ℂ => X-C (τ (α^n))) (mem_univ σ),
    derivative_mul,derivative_X_sub_C,one_mul,eval_add,eval_mul,eval_sub,
    eval_X,eval_C,sub_self,zero_mul,add_zero,eval_prod]
  simp only [eval_sub,eval_X,eval_C]

end ComplexGap.Dob


end Directions.Critical
