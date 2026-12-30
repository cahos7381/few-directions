module

public import Lift30.Background.Orders.LayerArcGeometry

/-!
# An exact angle criterion and a gap for unions of regular polygons
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.Wheel

/-- The angular condition also covers irrational rotations. -/
theorem jamison_layers_angles (hh : 3≤h) (hk : 2≤k) (hg : ‖g‖=1)
    (hd : Distinct (g^h) (2*k)) :
    ((∃ j<2*h, Attained (layers g h k) j) ↔ (k:ℝ)*angle (g^h)<2*Real.pi) ∧
      (IsLeast {j | Attained (layers g h k) j} (h+h%2) ↔ (k:ℝ)*angle (g^h)<2*Real.pi) :=
  let o : Stack g h k := ⟨hg,hd,hk,hh⟩
  ⟨o.low,o.minimum⟩

theorem jamison_layers_initial (hh : 3≤h) (hk : 2≤k) (hg : ‖g‖=1)
    (hd : Distinct (g^h) (2*k)) (ha : (k:ℝ)*angle (g^h)<2*Real.pi) :
    ∃ F : PlaneMap, Set.InjOn Complex.re ↑((layers g h k).image F) ∧
      vacancies ((layers g h k).image F) 0=h+h%2 := by
  have o : Stack g h k := ⟨hg,hd,hk,hh⟩
  exact (o.cert ha).realize o.model.unit

theorem jamison_layers_characterization (hn : 5≤P.card) (hh : 6≤h) :
    (OnEllipse P ∧ ¬FitsOrder P (lines P).card ∧ (lines P).card+h=2*P.card ∧
      ∃ (F : PlaneMap) (i : ℕ), Set.InjOn Complex.re ↑(P.image F) ∧
        vacancies (P.image F) i=h) ↔
    Even h ∧ ∃ (k : ℕ) (g : ℂ), 2≤k ∧ ‖g‖=1 ∧ Distinct (g^h) (2*k) ∧
      (k:ℝ)*angle (g^h)<2*Real.pi ∧ ∃ F : PlaneMap, P.image F=layers g h k := by
  rw [←Rim.presentation,layer_character hn hh]
  constructor
  · rintro ⟨he,k,w,o,ha,hf⟩
    exact ⟨he,k,w,o.width,o.unit,o.distinct,ha,hf⟩
  rintro ⟨he,k,w,hk,hw,hd,ha,hf⟩
  exact ⟨he,k,w,⟨hw,hd,hk,by omega⟩,ha,hf⟩

end Directions
