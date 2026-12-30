module

public import Lift30.Background.Groups.AbelianCoverExample

/-!
# All finite abelian equality cases with at least eight vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Pressure.Cover
variable {G : Type*} [CommGroup G] [DecidableEq G] {A H : Finset G}

theorem jamison_abelian_equality (hg : IsFiniteSubgroup H) (ha : A⊆H) :
    (8≤A.card ∧ restricted A=H ∧ 2*H.card+2*A.card=A.card^2+2) ↔
    ∃ p∈H, ∃ X Y, Cross H X Y ∧ A=translate p (axes X Y) :=
  Pressure.Cover.equality_iff hg ha

theorem jamison_abelian_parameters (hg : IsFiniteSubgroup H) (ha : A⊆H)
    (hn : 8≤A.card) (he : restricted A=H) (ht : 2*H.card+2*A.card=A.card^2+2) :
    A.card=8 ∧ H.card=25 ∧ ∀ x∈H, x^5=1 := by
  have f := to_edge hg ha hn he ht
  obtain ⟨hi,hc⟩ := abelian_inj f.group f.index
  rw [←he]
  exact ⟨f.parameters.1,f.parameters.2,fun _ hx => f.exponent hi hc hx⟩

theorem jamison_abelian_count (hg : IsFiniteSubgroup H) :
    (equalSets H).card=if FivePlane H then 375 else 0 :=
  count_equal_sets hg

theorem jamison_abelian_model : (equalSets (univ : Finset Square5)).card=375 :=
  plane5.count

end Directions
