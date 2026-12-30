/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticTwistCount

/-!
# Linear finite models for all central configurations under the radial gap
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace Compression

open Real (pi)
variable {ψ : ℂ → ℝ}

def Sufficient (C : ℕ) : Prop :=
  1≤C ∧ ∀ P : Finset ℂ, UnitSet P → P.Nonempty →
    (codes P).card≤3*P.card → ∀ t : ℕ, InOrbit P t → C*P.card<t →
      ∃ j, 0<j ∧ j<t ∧ ∀ x∈P, ∀ y∈P, 0<((x/y)^j).re

theorem sufficient : ∃ C : ℕ, Sufficient C := compress

def Small (P : Finset ℂ) (C : ℕ) : Prop := ∃ t : ℕ, 0<t ∧ t≤C*P.card ∧ InOrbit P t

variable {C : ℕ}

theorem Sufficient.lift_or_small (hC : Sufficient C) (hu : UnitSet P) (hn : P.Nonempty)
    (hm : (codes P).card≤3*P.card) (hs : Corona.classes P≤1) :
    Small P C ∨ ∃ ψ j f, Twisting P ψ j f := by
  by_cases h : Small P C
  · exact .inl h
  right
  have hp (x : ℂ) (hx : x∈P) (y : ℂ) (hy : y∈P) : φ x=φ y :=
    card_le_one.mp hs _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  obtain ⟨a,ha⟩ := hn
  have hh := pure_orbit hu (show P.Nonempty from ⟨a,ha⟩) (fun _ hx => hp _ hx _ ha)
  obtain ⟨ht,ho⟩ := Nat.find_spec hh
  have hl : C*P.card<Nat.find hh := lt_of_not_ge fun e => h ⟨_,ht,e,ho⟩
  obtain ⟨j,hj,hjt,hg⟩ := hC.2 _ hu ⟨a,ha⟩ hm _ ho hl
  obtain ⟨ψ,hψ⟩ := short_exists hu ⟨a,ha⟩ hp (fun e => Nat.find_min hh hjt ⟨hj,e⟩) hg
  obtain ⟨f,hf⟩ := add_char (targets P ψ)
  exact ⟨ψ,j,f,hψ,hf⟩

theorem Sufficient.rim (hC : Sufficient C) (hu : UnitSet P) (ha : AntipodeFree P)
    (hm : 8*(codes (insert 0 P)).card+26≤17*P.card) : Small P C := by
  have h := card_le_card (codes_mono (subset_insert 0 P))
  have hs : Corona.classes P≤1 := by
    by_contra! hc
    exact (radial_gap hu ha hc).not_ge hm
  rcases hC.lift_or_small hu (card_pos.mp (by omega)) (by omega) hs with e|⟨ψ,j,f,o⟩
  · exact e
  have he := radial_gap o.all_unit (o.anti ha) o.many
  rw [o.size] at he
  have := o.centre_counts
  omega

theorem finite_rims : ∃ C : ℕ, 1≤C ∧ ∀ P : Finset ℂ, UnitSet P → AntipodeFree P →
    8*(codes (insert 0 P)).card+26≤17*P.card → Small P C := by
  obtain ⟨C,hC⟩ := sufficient
  exact ⟨C,hC.1,fun _ => hC.rim⟩

end Compression

end Directions.BandGap.Lift.Drop.Gram.Window
