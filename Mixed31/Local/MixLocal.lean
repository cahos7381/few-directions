/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Boundary.MNInput
public import Mixed31.Local.MLocSparse

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed.Neigh

open LocalSize IntermediateField
open scoped Pointwise Topology

variable {K : IntermediateField ℚ ℂ} {u : ℂ} {H : ℕ}

theorem cover_alphabet (hu : u≠0) (hi : IsAlgebraic ℚ u) (hk : u∈K)
    (hH : 2≤H) (hmass : ∀ m:ℕ, weightedMass u ^ m ≤ ((digits H u m).card:ℝ)) :
    ∃ D c : ℕ, 0<D ∧ ∀ m : ℕ, 0<m →
      Nonempty (Cover K u (Real.log (weightedMass u)) D c m (digits H u m)) := by
  let F := ℚ⟮u⟯
  let : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hi.isIntegral
  let : NumberField F := NumberField.of_module_finite ℚ F
  let r : F := ⟨u,mem_adjoin_simple_self ℚ _⟩
  have hr : r≠0 := (map_ne_zero F.val).mp hu
  have hFK : F≤K := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hk)
  refine ⟨colours F,exponent F (4*H),colours_pos F,?_⟩
  intro m hm
  have hR : 0<radius H m := by
    have : 0<H := by omega
    unfold radius
    positivity
  obtain ⟨label,hlabel⟩ := LocalSize.cover F.val r hR
  refine ⟨{
    S := Mix.small F.val r (radius H m)
    W := Mix.small F.val r (3*radius H m)
    zero := Window.zero _ _ hR.le
    small := ?_
    nested := fun _ hx => Mix.nested hr hx
    wide := fun _ hx => Window.mono hx (by linarith)
    colour := label
    clique := hlabel
    offsets := fun _ ha _ hs => Mix.push hr ha hs
    pack := fun a _ => Mix.pack hr hm a
    nonempty := ⟨0,digit_zero hH u m⟩
    mass := ?_
  }⟩
  · rintro _ ⟨t,rfl,_⟩
    exact hFK t.property
  have hp := zero_lt_one.trans_le (Height.one_le_mass u)
  have he := Real.log_le_log (pow_pos hp m) (hmass m)
  rwa [Real.log_pow] at he

theorem covers (hu : u≠0) (hi : IsAlgebraic ℚ u) (hk : u∈K) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀≤H →
      ∃ D c : ℕ, 0<D ∧ ∀ m : ℕ, 0<m →
        Nonempty (Cover K u (Real.log (weightedMass u)) D c m (digits H u m)) := by
  obtain ⟨H,hH⟩ := digits_lower_algebraic u hi
  exact ⟨max H 2,fun H' h => cover_alphabet hu hi hk (le_of_max_le_right h)
    (hH H' (le_of_max_le_left h))⟩

end Mixed.Neigh

end ComplexGap


end Directions.Critical
