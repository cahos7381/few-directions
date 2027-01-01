/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.CGCyclicRate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Upper bounds for cyclic height families with polynomial translations. -/

namespace ComplexGap

open Polynomial Real

variable {q : ℂ} {d : ℕ} {S : Finset Chart} {V : Finset ℂ} {P : ℤ[X]} {ε : ℝ}

/-- Algebraic multipliers. The number of translation generators multiplies log Mahler measure. -/
theorem cyclic_upper_mahler (hq : q≠0) (v : Fin d → ℂ)
    (hv : V.Nonempty) (hn : ∀ t∈V,t≠0)
    (hs : ∀ z∈S,∀ t∈V,z.1*t∈V∪V.image (q*·))
    (ht : ∀ z∈S,∀ t∈V,z.2/(z.1*t) ∈ Submodule.span ℤ {x : ℂ | ∃ i : Fin d, ∃ j : ℕ, x=q^j*v i})
    (hp : P≠0) (hz : aeval q P=0) (he : 0<ε) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      (((S.biUnion fun z => A.image (act z)) \ A).card:ℝ)*log k ≤
        (k:ℝ)*((d:ℝ)*log (P.map (algebraMap ℤ ℂ)).mahlerMeasure+ε) := by
  obtain ⟨D⟩ := Cyclic.targets_data v ht
  exact Cyclic.mahler D ⟨hq,hv,hn,hs⟩ hp hz he W

/-- For a fixed family the additive remainder is bounded, uniformly in the chosen finite marks. -/
theorem cyclic_upper_refined (hq : q≠0) (v : Fin d → ℂ)
    (hv : V.Nonempty) (hn : ∀ t∈V,t≠0)
    (hs : ∀ z∈S,∀ t∈V,z.1*t∈V∪V.image (q*·))
    (ht : ∀ z∈S,∀ t∈V,z.2/(z.1*t) ∈ Submodule.span ℤ {x : ℂ | ∃ i : Fin d, ∃ j : ℕ, x=q^j*v i}) :
    ∃ C : ℝ, 0<C ∧ ∀ W : Finset ℂ, ∀ᶠ k : ℕ in atTop,
      ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
        (((S.biUnion fun z => A.image (act z)) \ A).card:ℝ)*log k ≤
          (k:ℝ)*((d:ℝ)*log (log k)+C) := by
  obtain ⟨D⟩ := Cyclic.targets_data v ht
  have hC : 0≤log D.C := log_nonneg (by exact_mod_cast (show 1≤D.C from (Nat.le_succ 1).trans D.hc))
  refine ⟨(d:ℝ)*log D.C+2*S.card+1,by positivity,?_⟩
  intro W
  filter_upwards [Cyclic.universal D ⟨hq,hv,hn,hs⟩ zero_lt_one W] with k h
  rwa [←add_assoc _ _ (1:ℝ)]

theorem cyclic_upper_universal (hq : q≠0) (v : Fin d → ℂ)
    (hv : V.Nonempty) (hn : ∀ t∈V,t≠0)
    (hs : ∀ z∈S,∀ t∈V,z.1*t∈V∪V.image (q*·))
    (ht : ∀ z∈S,∀ t∈V,z.2/(z.1*t) ∈ Submodule.span ℤ {x : ℂ | ∃ i : Fin d, ∃ j : ℕ, x=q^j*v i})
    (he : 0<ε) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
      (((S.biUnion fun z => A.image (act z)) \ A).card:ℝ)*log k ≤
        (k:ℝ)*((d:ℝ)+ε)*log (log k) := by
  obtain ⟨C,_,h⟩ := cyclic_upper_refined hq v hv hn hs ht
  have ht' : Tendsto (fun k : ℕ => log (log (k:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h W,ht'.eventually (eventually_ge_atTop (C/ε))] with k hk hl
  obtain ⟨A,hA,hcard,hcost⟩ := hk
  refine ⟨A,hA,hcard,hcost.trans ?_⟩
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ((div_le_iff₀' he).mp hl)) (by positivity)

end ComplexGap

end Directions.Critical
