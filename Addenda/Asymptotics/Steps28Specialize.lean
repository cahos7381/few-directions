module

public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Bounded-degree specializations of a finitely generated algebra

A nonzero element of a fixed affine domain over the rationals survives some
specialization into a number field. A single degree bound works for all elements,
including products chosen after the bound.
-/

@[expose] public section
noncomputable section

open Finset Module

namespace Directions.BandGap.Escape28.Clock.Steps

variable (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R]

def Separates (k : ℕ) : Prop :=
  ∀ a : R, a ≠ 0 → ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E),
    FiniteDimensional ℚ E ∧ finrank ℚ E ≤ k ∧ ∃ f : R →ₐ[ℚ] E, f a ≠ 0

theorem separates [Algebra.FiniteType ℚ R] : ∃ k, 0 < k ∧ Separates R k := by
  classical
  obtain ⟨s,g,hi,hf⟩ := exists_finite_inj_algHom_of_fg ℚ R
  let A := MvPolynomial (Fin s) ℚ
  let : Algebra A R := g.toRingHom.toAlgebra
  have : Module.Finite A R := hf
  have : Algebra.IsIntegral A R := Algebra.IsIntegral.of_finite A R
  obtain ⟨k,b,hb⟩ := Module.Finite.exists_fin (R := A) (M := R)
  refine ⟨k+1,Nat.succ_pos _,fun a ha => ?_⟩
  have hn : (Ideal.span {a} : Ideal R).under A ≠ ⊥ :=
    Ideal.under_ne_bot_of_integral_mem ha (Ideal.subset_span (Set.mem_singleton a))
      (Algebra.IsIntegral.isIntegral a)
  obtain ⟨p,hp,hp'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨t,ht⟩ : ∃ t, MvPolynomial.eval t p ≠ 0 := by
    by_contra! h
    exact hp' (MvPolynomial.funext fun x => by rw [h,map_zero])
  let f : A →+* ℚ := MvPolynomial.eval t
  have hmax : (RingHom.ker f).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective f fun q => ⟨MvPolynomial.C q,MvPolynomial.eval_C q⟩
  have hu : (⊥ : Ideal R).under A ≤ RingHom.ker f := by
    intro x hx
    have hx' : g x = 0 := (Ideal.mem_bot.mp ((Ideal.mem_under A _).mp hx))
    rw [hi (hx'.trans (map_zero g).symm)]
    exact Ideal.zero_mem _
  obtain ⟨Q,_,hprime,hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (RingHom.ker f) (⊥ : Ideal R) hu
  have : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) Q
    (by rw [hQ]; exact hmax)
  let : Field (R ⧸ Q) := Ideal.Quotient.field Q
  let e := Ideal.Quotient.mkₐ ℚ Q
  have hk (z : A) : e (g z) = algebraMap ℚ (R ⧸ Q) (f z) := by
    have hv : z - algebraMap ℚ A (f z) ∈ Q.under A := by
      rw [hQ,RingHom.mem_ker,map_sub]
      exact sub_eq_zero.mpr (show f z = f (MvPolynomial.C (f z)) from
        (MvPolynomial.eval_C _).symm)
    have hz : e (g (z - algebraMap ℚ A (f z))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.mem_under A Q).mp hv)
    rwa [map_sub,g.commutes,map_sub,e.commutes,sub_eq_zero] at hz
  have htop : Submodule.span ℚ (Set.range (e ∘ b)) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℚ Q x
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun A (v := b) (x := y)).mp
      (by rw [hb]; trivial)
    rw [← hc,map_sum]
    apply Submodule.sum_mem
    intro i _
    change e (g (c i) * b i) ∈ _
    rw [map_mul,hk,← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hd := finrank_le_of_span_eq_top htop
  rw [Fintype.card_fin] at hd
  refine ⟨R ⧸ Q,inferInstance,inferInstance,Module.Finite.of_fg_top
    (htop ▸ Submodule.fg_span (Set.finite_range (e ∘ b))),hd.trans (Nat.le_succ _),e,?_⟩
  intro hz
  have haQ : a ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hz
  have pp : p ∈ Q.under A := (Ideal.mem_under A Q).mpr
    ((Q.span_singleton_le_iff_mem.mpr haQ) ((Ideal.mem_under A _).mp hp))
  rw [hQ,RingHom.mem_ker] at pp
  exact ht pp

end Directions.BandGap.Escape28.Clock.Steps
