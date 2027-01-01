/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Mahler.AQBasic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {q x y : ℂ} {H n i : ℕ}

namespace Height

abbrev gen (q : ℂ) : ℚ⟮q⟯ := AdjoinSimple.gen ℚ q

theorem gen_map (q : ℂ) : algebraMap ℚ⟮q⟯ ℂ (gen q)=q := AdjoinSimple.algebraMap_gen ..

theorem gen_product (hq : IsAlgebraic ℚ q) [FiniteDimensional ℚ ℚ⟮q⟯]
    {A : Type*} [CommMonoid A] (f : ℂ → A) :
    (∏ σ : ℚ⟮q⟯ →ₐ[ℚ] ℂ, f (σ (gen q))) =
      (((primitivePoly q).aroots ℂ).map f).prod := by
  let pb := adjoin.powerBasis hq.isIntegral
  let e : (ℚ⟮q⟯ →ₐ[ℚ] ℂ) ≃ {z // z ∈ (minpoly ℚ pb.gen).aroots ℂ} := pb.liftEquiv'
  have hh : ((minpoly ℚ pb.gen).aroots ℂ).Nodup :=
    nodup_roots (.map (IsSeparable.of_integral ℚ _))
  have he : minpoly ℚ pb.gen = minpoly ℚ q := by
    rw [←minpoly.algebraMap_eq (algebraMap ℚ⟮q⟯ ℂ).injective,adjoin.powerBasis_gen,
      AdjoinSimple.algebraMap_gen]
  rw [root_identity hq,←he,show gen q=pb.gen from (adjoin.powerBasis_gen _).symm]
  rw [Fintype.prod_equiv e (fun σ => f (σ pb.gen)) (fun z => f z.val)
    (by intro σ;simp [e,PowerBasis.liftEquiv'_apply_coe])]
  rw [Finset.prod_mem_multiset _ _ f (fun _ => rfl),Finset.prod_eq_multiset_prod,
    Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hh]

theorem emb_card (hq : IsAlgebraic ℚ q) [FiniteDimensional ℚ ℚ⟮q⟯] :
    Fintype.card (ℚ⟮q⟯ →ₐ[ℚ] ℂ) = (minpoly ℚ q).natDegree := by
  rw [AlgHom.card,adjoin.finrank hq.isIntegral]

theorem mass_formula (hq : IsAlgebraic ℚ q) [FiniteDimensional ℚ ℚ⟮q⟯] :
    weightedMass q=(denom q:ℝ)*∏ σ : ℚ⟮q⟯ →ₐ[ℚ] ℂ, max 1 ‖σ (gen q)‖ := by
  exact congrArg ((denom q:ℝ)*·) (gen_product hq (fun z=>max 1 ‖z‖)).symm

theorem denom_eq_one (hi : IsIntegral ℤ q) : denom q=1 := by
  obtain ⟨f,hf⟩ := primitive_dvd (minpoly ℤ q) (minpoly.aeval ℤ q)
  have hm := (minpoly.monic hi).leadingCoeff
  rw [hf,leadingCoeff_mul] at hm
  have hh := congrArg Int.natAbs hm
  rw [Int.natAbs_mul,Int.natAbs_one] at hh
  exact Nat.eq_one_of_mul_eq_one_right hh

theorem integral_mass (hi : IsIntegral ℤ q) : weightedMass q=mass q := by
  let := adjoin.finiteDimensional (hi.tower_top (A:=ℚ))
  rw [mass_formula (hi.tower_top (A:=ℚ)).isAlgebraic,denom_eq_one hi,Nat.cast_one,one_mul,
    mass_eq hi]

theorem eval_prod (hq : IsAlgebraic ℚ q) [FiniteDimensional ℚ ℚ⟮q⟯] (g : ℤ[X]) :
    (((primitivePoly q).aroots ℂ).map
      (fun z => eval z (g.map (algebraMap ℤ ℂ)))).prod =
      ∏ σ : ℚ⟮q⟯ →ₐ[ℚ] ℂ, σ (aeval (gen q) g) := by
  rw [←gen_product hq]
  refine prod_congr rfl fun σ _ => ?_
  rw [eval_map,←aeval_def]
  exact aeval_algHom_apply (σ.restrictScalars ℤ) (gen q) g

theorem norm_denom (q : ℂ) :
    ‖algebraMap ℤ ℂ (primitivePoly q).leadingCoeff‖ = (denom q:ℝ) := by
  rw [algebraMap_int_eq,Int.coe_castRingHom,Complex.norm_intCast,←Int.cast_abs,
    ←Int.natCast_natAbs,Int.cast_natCast]
  rfl

/-- Absolute value of the integer resultant, allowing a zero leading
coefficient at the selected degree bound for the second polynomial. -/
theorem resultant_norm (hq : IsAlgebraic ℚ q) [FiniteDimensional ℚ ℚ⟮q⟯]
    (g : ℤ[X]) (hg : g.natDegree ≤ n) :
    ‖algebraMap ℤ ℂ (resultant (primitivePoly q) g (primitivePoly q).natDegree n)‖ =
      (denom q:ℝ)^n * ∏ σ : ℚ⟮q⟯ →ₐ[ℚ] ℂ, ‖σ (aeval (gen q) g)‖ := by
  let φ := algebraMap ℤ ℂ
  have hφ := FaithfulSMul.algebraMap_injective ℤ ℂ
  have he := resultant_eq_prod_eval ((primitivePoly q).map φ) (g.map φ) n
    (natDegree_map_le.trans hg) (IsAlgClosed.splits _)
  rw [natDegree_map_eq_of_injective hφ,resultant_map_map,leadingCoeff_map_of_injective hφ] at he
  have hu := eval_prod hq g
  rw [aroots_def] at hu
  rw [he,hu,norm_mul,norm_pow,norm_denom,norm_prod]

theorem norm_lower (hq : IsAlgebraic ℚ q) [FiniteDimensional ℚ ℚ⟮q⟯]
    (g : ℤ[X]) (hg : g.natDegree ≤ n) (hn : aeval (gen q) g ≠ 0) :
    1 ≤ (denom q:ℝ)^n * ∏ σ : ℚ⟮q⟯ →ₐ[ℚ] ℂ, ‖σ (aeval (gen q) g)‖ := by
  let a := resultant (primitivePoly q) g (primitivePoly q).natDegree n
  have ha : a≠0 := by
    intro he
    have hu : 0 < ‖algebraMap ℤ ℂ a‖ := by
      unfold a
      rw [resultant_norm hq g hg]
      exact mul_pos (pow_pos (by exact_mod_cast denom_pos q) _)
        (prod_pos fun σ _ => norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hn))
    rw [he,map_zero,norm_zero] at hu
    exact hu.false
  rw [←resultant_norm hq g hg,algebraMap_int_eq,Int.coe_castRingHom,Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs ha

end Height

end ComplexGap


end Directions.Critical
