/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FringeDeep

/-!
# The three-direction boundary over any field of bounded order
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


def ThreeCases (K : IntermediateField ℚ ℝ) (P : Finset ℂ)
    (E : Finset ℂ → Prop) : Prop :=
  ∃ F : PlaneMap, E (P.image F) ∨ (∃ α δ, Parabolic (P.image F) α δ) ∨
    (∃ α β k d₀, Hyperbolic (P.image F) α β k d₀ ∧ β+β⁻¹∈K)

theorem catalogue_iff :
    Catalogue K P 3 ↔ ThreeCases K P (Outer K · 3) := by
  constructor
  · rintro (⟨F,hF⟩|⟨h,_⟩|⟨_,F,hF⟩)
    · exact ⟨F,.inl hF⟩
    · omega
    exact ⟨F,.inr hF⟩
  rintro ⟨F,hF|hF⟩
  · exact .inl ⟨F,hF⟩
  exact .inr (.inr ⟨rfl,F,hF⟩)

theorem outer_three (hb : OrderBound K t) (hn : 4*t<P.card) :
    Outer K P 3 ↔ ThreeStack K P := by
  rw [←outer_iff hb hn (by decide)]
  exact ⟨fun ⟨hu,hp,he⟩ => (stack_three (five_phases hu hp hb hn)).mp ⟨hu,hp,he⟩,
    ThreeStack.result⟩

theorem all_three (h : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) t (P : Finset ℂ), OrderBound K t →
      N≤P.card → 4*t+1<P.card →
      (General P ∧ Over K P ∧ (lines P).card+3=2*P.card ↔
        ThreeCases K P (ThreeStack K)) := by
  obtain ⟨N,hN⟩ := all_catalogue h
  refine ⟨N,fun K t P hb hn ht => ?_⟩
  rw [hN K t P 3 hb hn ht le_rfl,catalogue_iff]
  exact exists_congr fun F : PlaneMap => or_congr
    (outer_three hb (by rw [card_image_of_injective _ F.injective];omega)) Iff.rfl

theorem small_three_fields (h : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) (P : Finset ℂ), OrderBound K 6 → N≤P.card →
      (General P ∧ Over K P ∧ (lines P).card+3=2*P.card ↔
        ThreeCases K P (SmallStack K)) := by
  obtain ⟨N,hN⟩ := all_catalogue h
  refine ⟨max N 26,fun K P hb hn => ?_⟩
  rw [hN K 6 P 3 hb (by omega) (by omega) le_rfl,catalogue_iff]
  exact exists_congr fun F : PlaneMap => or_congr
    (outer_small hb (by rw [card_image_of_injective _ F.injective];omega)) Iff.rfl

end Directions.BandGap.Lift.Drop.Gram.Three
