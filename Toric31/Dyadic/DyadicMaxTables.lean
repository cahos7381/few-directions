/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Dyadic.DyadicMaxRational

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Transfer.Dyadic

open Levels RealModel
open scoped Topology

variable {d n s k : ℕ} {V : Finset (ℝ × ℝ)}

/-- The polynomial template depends on a finite choice of a distinguished
row and an assignment of the other points to rows. -/
theorem finite_plans (d n : ℕ) : Finite (Plan d n) := by
  apply Finite.of_injective (fun P : Plan d n => (P.base,P.row))
  rintro ⟨i,f,h⟩ ⟨j,g,k⟩ he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  rfl

theorem Plan.generic_eq (P : Plan d n) {x y : Fin (d+1) → ℂ}
    (hx : AlgebraicIndependent ℚ x) (hy : AlgebraicIndependent ℚ y) (k : ℕ) (b : Bool) :
    attainable (P.points x) k b = attainable (P.points y) k b := by
  obtain ⟨_,h,h'⟩ := ((P.frozen hx k).and (P.frozen hy k)).exists
  exact (h k le_rfl b).symm.trans (h' k le_rfl b)

/-- One specialization parameter works for every incidence plan of these
dimensions, every generic specialization, every smaller size and both marks. -/
theorem all_plans (d n K : ℕ) :
    ∀ᶠ m in atTop, ∀ P : Plan d n, ∀ x : Fin (d+1) → ℂ,
      AlgebraicIndependent ℚ x → ∀ k ≤ K, ∀ b : Bool,
        attainable (P.points (power_point m)) k b = attainable (P.points x) k b := by
  let _ := finite_plans d n
  obtain ⟨y,hy,_,_⟩ := Examples.independent (d+1)
  refine eventually_all.mpr fun P => ?_
  filter_upwards [P.frozen hy K] with m hm x hx k hk b
  exact (hm k hk b).trans (P.generic_eq hy hx k b)

/-- A finite horizon can be matched using rational baselines and integral
coordinates, uniformly even over the bounded template dimensions. -/
theorem all_tables (N K : ℕ) :
    ∀ᶠ m in atTop, ∀ d ≤ N, ∀ n ≤ N, 1 ≤ n → ∀ P : Plan d n,
      ∃ V : Finset (ℝ × ℝ), Eligible d (n+1) V ∧
        liftTemplate V = P.points (power_point m) ∧
        ∀ x : Fin (d+1) → ℂ, AlgebraicIndependent ℚ x →
          ∀ k ≤ K, ∀ b : Bool, rationalAttainable V k b = attainable (P.points x) k b := by
  refine (eventually_all_finite (Set.finite_Iic N)).mpr fun d _ =>
    (eventually_all_finite (Set.finite_Iic N)).mpr fun n _ => ?_
  filter_upwards [eventually_ge_atTop 1,all_plans d n K] with m hm ha hn P
  obtain ⟨V,hV,he⟩ := (P.sample hn hm).realize
  refine ⟨V,hV,he,fun x hx k hk b => ?_⟩
  rw [of_rational hV.1.rational,he]
  exact ha P x hx k hk b

theorem Plan.each_size (P : Plan d n) (hn : 1≤n) (K : ℕ) :
    ∃ V : Finset (ℝ × ℝ), Eligible d (n+1) V ∧
      ∀ x : Fin (d+1) → ℂ, AlgebraicIndependent ℚ x →
        ∀ k ≤ K, ∀ b : Bool, rationalAttainable V k b = attainable (P.points x) k b := by
  obtain ⟨_,hm⟩ := (all_tables (max d n) K).exists
  obtain ⟨V,hV,_,he⟩ := hm d (le_max_left _ _) n (le_max_right _ _) hn P
  exact ⟨V,hV,he⟩

end Directions.Critical.ComplexGap.Transfer.Dyadic
