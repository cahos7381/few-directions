/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftFan

/-!
# Any nonaffine row has a point looking in three directions
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Incidence

open MeasureTheory Topology Function Rank
open Directions.LatticeGap

variable {v z : ℤ → ℝ} {a b c d : ℤ}

abbrev sight (v z : ℤ → ℝ) (i j : ℤ) := ray (marks v z i) (marks v z j)


def Straight (v z : ℤ → ℝ) := ∃ A D : ℝ, ∀ i, z i = A*v i + D

theorem sight_mul (hv : Injective v) (z : ℤ → ℝ) (h : a ≠ b) :
    sight v z a b * (v b-v a) = z b-z a :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr (hv.ne h.symm))

theorem turn (hv : Injective v) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he : sight v z a b = sight v z a c) : sight v z b a = sight v z b c := by
  have h := sight_mul hv z hac
  rw [← he] at h
  change (z a-z b)/(v a-v b) = (z c-z b)/(v c-v b)
  rw [← neg_sub (z b) (z a),← neg_sub (v b) (v a),neg_div_neg_eq]
  refine (eq_div_iff (sub_ne_zero.mpr (hv.ne hbc.symm))).mpr ?_
  change sight v z a b * _ = _
  linear_combination h - sight_mul hv z hab

theorem corner (hv : Injective v) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he : sight v z a b ≠ sight v z a c) : sight v z c a ≠ sight v z c b :=
  fun hh => he (turn hv hac.symm hbc.symm hab hh).symm

theorem open_gap (hv : Injective v) (z : ℤ → ℝ) (h : a ≠ b) :
    gap 0 (marks v z a) (marks v z b) :=
  abs_pos.mpr (sub_ne_zero.mpr (hv.ne h.symm))

theorem move_center (hv : Injective v) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (he : sight v z a b ≠ sight v z a c) (hf : sight v z a b = sight v z a d) :
    Fan 0 (marks v z c) (marks v z a) (marks v z b) (marks v z d) := by
  refine ⟨open_gap hv _ hac.symm,open_gap hv _ hbc.symm,open_gap hv _ hcd,open_gap hv _ hab,
    open_gap hv _ had,open_gap hv _ hbd,corner hv hab hac hbc he,
    corner hv had hac hcd.symm (hf ▸ he),?_⟩
  refine corner hv hbd hbc hcd.symm ?_
  intro hh
  exact he (turn hv hab.symm hbc hac ((turn hv hab had hbd hf).trans hh))

theorem sight_triangle (hv : Injective v) (hn : ¬Straight v z) :
    ∃ c : ℤ, 0 ≠ c ∧ 1 ≠ c ∧ sight v z 0 1 ≠ sight v z 0 c := by
  by_contra! he
  apply hn
  refine ⟨sight v z 0 1,z 0-sight v z 0 1*v 0,fun j => ?_⟩
  by_cases h₀ : 0 = j
  · rw [← h₀]; ring
  have hx : sight v z 0 1 = sight v z 0 j := by
    by_cases h₁ : 1 = j
    · rw [← h₁]
    exact he j h₀ h₁
  rw [hx]
  linear_combination -(sight_mul hv z h₀)

theorem find_fan (hv : Injective v) (hn : ¬Straight v z) :
    ∃ a b c d, Fan 0 (marks v z a) (marks v z b) (marks v z c) (marks v z d) := by
  obtain ⟨c,hc,hc',ht⟩ := sight_triangle hv hn
  let d := max c 1 + 1
  have hd : (0:ℤ) ≠ d := by unfold d;omega
  have hd' : (1:ℤ) ≠ d := by unfold d;omega
  have hcd : c ≠ d := by unfold d;omega
  by_cases h : sight v z 0 1 = sight v z 0 d
  · exact ⟨_,_,_,_,move_center hv zero_ne_one hc hc' hd hd' hcd ht h⟩
  by_cases h' : sight v z 0 c = sight v z 0 d
  · exact ⟨_,_,_,_,move_center hv hc zero_ne_one hc'.symm hd hcd hd' ht.symm h'⟩
  exact ⟨0,1,c,d,open_gap hv _ zero_ne_one,open_gap hv _ hc,open_gap hv _ hd,
    open_gap hv _ hc',open_gap hv _ hd',open_gap hv _ hcd,ht,h,h'⟩

end Directions.BandGap.Lift.Incidence
