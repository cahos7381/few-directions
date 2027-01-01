/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.RankCharge
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace MixedRank
open Fibres Real
variable {A B : Finset ℂ} {H : AddSubgroup ℂ} {r e : ℕ}
variable {ι : Type*} {v : ι → ℂ} {x t u : ℂ}

variable {K : IntermediateField ℚ ℂ}

/-- The translations from B dilated by a multiplier v form a subset of the K-line Kv. -/
private theorem line (hk : 2*r ≤ A.card) (hB : 0 ∈ B) (hb : ∀ z ∈ B, z ∈ K)
    (ht : t ≠ 0) (hm : ∀ z ∈ B, Step A r (z*t)) :
    (A.card:ℝ)/2 * log B.card ≤
      entropy A (Submodule.span K ({t}:Set ℂ)).toAddSubgroup := by
  let U := B.image (·*t)
  have h₀ : 0 ∈ U := mem_image.mpr ⟨0,hB,zero_mul _⟩
  have h : Moves A r U := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact hm z hz
  have hc : U.card = B.card :=
    card_image_of_injective B (fun _ _ hh => mul_right_cancel₀ ht hh)
  rw [←hc]
  apply many hk h h₀
  intro u hu
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  exact Submodule.mem_span_singleton.mpr ⟨(⟨z, hb z hz⟩:K), rfl⟩

private theorem independent_lines (hk : 2*r ≤ A.card) (hB : 0 ∈ B)
    (hb : ∀ z ∈ B, z ∈ K) (hv : LinearIndependent K v)
    (hm : ∀ i, ∀ z ∈ B, Step A r (z*v i)) (s : Finset ι) :
    (s.card:ℝ) * ((A.card:ℝ)/2 * log B.card) ≤
      entropy A (Submodule.span K (v '' (s : Set ι))).toAddSubgroup := by
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty, Nat.cast_zero, zero_mul]
    exact entropy_nonnegative _ _
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine (add_le_add ih (line hk hB hb (hv.ne_zero i) (hm i))).trans (chain ?_ ?_ ?_ A)
    · intro t ht hu
      have hd := hv.disjoint_span_image (s := ↑s) (t := {i})
        (Set.disjoint_singleton_right.mpr (show i ∉ (↑s : Set ι) from hi))
      rw [Set.image_singleton] at hd
      apply (Submodule.mem_bot K).mp
      rw [← disjoint_iff.mp hd]
      exact ⟨ht, hu⟩
    · exact (Submodule.toAddSubgroup_le _ _).mpr (Submodule.span_mono
        (Set.image_mono (by simp)))
    · exact (Submodule.toAddSubgroup_le _ _).mpr (Submodule.span_mono
        (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem v (by simp))))

/-- A product of independent scalar directions and a finite alphabet of shifts.
Every shift in every direction must move at most half the set. -/
theorem product (ha : A.Nonempty) (hk : 2*r ≤ A.card) (hB : 0 ∈ B)
    (hb : ∀ z ∈ B, z ∈ K) (hv : LinearIndependent K v)
    (hm : ∀ i, ∀ z ∈ B, Step A r (z*v i)) (s : Finset ι) :
    (s.card:ℝ) * log B.card ≤ 2 * log A.card := by
  have h := (independent_lines hk hB hb hv hm s).trans (entropy_ceiling _ _)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha))
  linarith only [h]

theorem word_independent (hv : AlgebraicIndependent K q) (n : ℕ) :
    LinearIndependent K (Dimension.word (n:=n) q) := by
  let f := fun a : Fin d → Fin (n+1) =>
    Finsupp.equivFunOnFinite.symm (fun i => (a i : ℕ))
  have hf : Function.Injective f := by
    intro a b h
    funext i
    exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
  have h := (MvPolynomial.basisMonomials (Fin d) K).linearIndependent.map'
    (MvPolynomial.aeval q).toLinearMap (LinearMap.ker_eq_bot.mpr hv)
  rw [MvPolynomial.coe_basisMonomials] at h
  convert h.comp f hf using 1
  funext a
  change _ = MvPolynomial.aeval q (MvPolynomial.monomial (f a) (1:K))
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  simp [Dimension.word, f]

end MixedRank

end ComplexGap


end Directions.Critical
