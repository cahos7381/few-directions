/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixOrder

/-!
# Archimedean bounds for products of cyclotomic integers
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
namespace Six
open _root_.Directions.Torsion IntermediateField
open scoped ComplexConjugate
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- The proof from `Directions.Mantle27TorusKronecker` also works for a closed disk. -/
private theorem integral_disk_torsion {x : K} (hn : x ≠ 0) (hi : IsIntegral ℤ x)
    (hu : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ x^n = 1 := by
  let d := Module.finrank ℚ K
  let B := d.choose (d/2)
  have fin := bUnion_roots_finite (algebraMap ℤ K) d (Set.finite_Icc (-(B:ℤ)) (B:ℤ))
  have hw (n : ℕ) : x^n ∈ ⋃ f, ⋃ (_ : f.natDegree ≤ d ∧
      ∀ i, f.coeff i ∈ Set.Icc (-(B:ℤ)) (B:ℤ)),
      ((Polynomial.map (algebraMap ℤ K) f).roots.toFinset : Set K) := by
    let p := minpoly ℤ (x^n)
    have ht : IsIntegral ℤ (x^n) := hi.pow _
    have hp : p.Monic := minpoly.monic ht
    have hm : minpoly ℚ (x^n) = p.map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ht
    have hd : p.natDegree ≤ d := by
      rw [← hp.natDegree_map (algebraMap ℤ ℚ),← hm]
      exact minpoly.natDegree_le _
    have hr (z) (hz : z ∈ (p.map (algebraMap ℤ ℂ)).roots) : ‖z‖ ≤ 1 := by
      have h' : z ∈ (minpoly ℚ (x^n)).rootSet ℂ := by
        rw [hm,Polynomial.rootSet]
        simp only [aroots,Polynomial.map_map,← IsScalarTower.algebraMap_eq]
        exact Multiset.mem_toFinset.mpr hz
      obtain ⟨σ,rfl⟩ :=
        (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ (x^n)).symm.subset h'
      change ‖σ (x^n)‖ ≤ 1
      rw [map_pow,norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hu _)
    have hc (i : ℕ) : p.coeff i ∈ Set.Icc (-(B:ℤ)) (B:ℤ) := by
      have h := coeff_bdd_of_roots_le (algebraMap ℤ ℂ) hp (IsAlgClosed.splits _) hd hr i
      rw [coeff_map] at h
      have h' : |(p.coeff i : ℤ)| ≤ (B:ℤ) := by
        change ‖(↑(p.coeff i) : ℂ)‖ ≤ _ at h
        rw [max_self,one_pow,one_mul,Complex.norm_intCast] at h
        exact_mod_cast h
      exact abs_le.mp h'
    apply Set.mem_iUnion.mpr
    refine ⟨p,Set.mem_iUnion.mpr ⟨⟨hd,hc⟩,Multiset.mem_toFinset.mpr ?_⟩⟩
    exact (Polynomial.mem_roots (hp.map (algebraMap ℤ K)).ne_zero).mpr
      (by rw [IsRoot,eval_map];exact minpoly.aeval ℤ (x^n))
  obtain ⟨a,_,b,_,hne,he⟩ := Set.Infinite.exists_ne_map_eq_of_mapsTo
    (f:=fun n : ℕ => x^n) Set.infinite_univ (fun n _ => hw n) fin
  have h (a b : ℕ) (hl : a < b) (he : x^a=x^b) :
      ∃ n : ℕ, 0 < n ∧ x^n=1 := by
    refine ⟨b-a,Nat.sub_pos_of_lt hl,?_⟩
    apply mul_right_cancel₀ (pow_ne_zero a hn)
    rw [← pow_add,Nat.sub_add_cancel hl.le,one_mul,he]
  rcases hne.lt_or_gt with hl|hl
  · exact h a b hl he
  exact h b a hl he.symm

theorem disk {a : ℂ} (ha : IsIntegral ℤ a) (hn : a≠0)
    (he : ∀ σ : ℂ ≃+* ℂ, ‖σ a‖≤1) : ‖a‖=1 := by
  let L := ℚ⟮a⟯
  let z : L := AdjoinSimple.gen ℚ a
  have ht : IsIntegral ℚ a := ha.tower_top
  let : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional ht
  have hz : z≠0 := fun e => hn (congrArg Subtype.val e)
  have hi : IsIntegral ℤ z := IsIntegral.tower_bot
    (algebraMap L ℂ).injective (show IsIntegral ℤ (algebraMap L ℂ z) from ha)
  have hs (σ : L →ₐ[ℚ] ℂ) : ‖σ z‖≤1 := by
    have hp : minpoly ℚ a=minpoly ℚ (σ z) := by
      rw [minpoly.algHom_eq σ σ.injective z]
      exact minpoly.algebraMap_eq (algebraMap L ℂ).injective z
    obtain ⟨τ,hτ⟩ := Ten28.extend ht.isAlgebraic hp
    rw [←hτ]
    exact he τ
  obtain ⟨n,hp,hq⟩ := integral_disk_torsion hz hi hs
  apply root_unit hp
  have h := congrArg (algebraMap L ℂ) hq
  rw [map_pow,map_one] at h
  exact h

theorem large {a : ℂ} (ha : IsIntegral ℤ a) (hn : a≠0) :
    ∃ σ : ℂ ≃+* ℂ, 1≤‖σ a‖ := by
  by_contra! he
  exact (he (RingEquiv.refl ℂ)).ne (disk ha hn (fun σ => (he σ).le))

end Six
end Fu

end Directions.BandGap.Lift
