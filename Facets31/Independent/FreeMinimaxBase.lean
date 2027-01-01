/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.FreeRaised

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Free

open Real Fibres Label IntermediateField
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {d r k : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}

open GrowthTypes
variable {b : Bool} {s t : ℕ} {C : ℝ} {u : ℕ → ℕ}

open RealModel
variable {U : Finset (ℝ × ℝ)}

def possible (d s k : ℕ) (b : Bool) : Set ℕ :=
  {e | ∃ T : Finset Point, (∀ w∈T,w.2≠0) ∧ T.card=s+1 ∧
    (heights T).card≤d+1 ∧ Fibres.leastExcess T k b=e}

def possibleReal (d s k : ℕ) (b : Bool) : Set ℕ :=
  {e | ∃ U : Finset (ℝ × ℝ), Cartesian.Raised U ∧ U.card=s+1 ∧
    (U.image Prod.snd).card=d+1 ∧ Cartesian.leastExcess U k b=e}

theorem possibleReal_sub (d s k : ℕ) (b : Bool) :
    possibleReal d s k b ⊆ possible d s k b := by
  rintro e ⟨U,ht,hc,hh,rfl⟩
  exact ⟨_,(Cartesian.raised_iff.mp ht).2.external,(lift_card U).trans hc,
    ((lift_heights U).trans hh).le,(Cartesian.least_eq U k b).symm⟩

theorem possible_bdd (d s : ℕ) (hk : 2≤k) (b : Bool) : BddAbove (possible d s k b) := by
  refine ⟨(k+(s+1))*(k+(s+1)),?_⟩
  rintro e ⟨T,he,hc,_,rfl⟩
  obtain ⟨A,⟨hA,_⟩,ha⟩ := minimum_attained T hk b
  have hu : (directions (scene A T)).card ≤ (scene A T).offDiag.card := card_image_le
  rw [offDiag_card,scene_card A he,hA,hc] at hu
  rw [←ha,excess,hA]
  omega

theorem possible_upper (hd : 1≤d) {a : ℝ} (ha : cost d (s-1)<a) :
    ∀ᶠ k : ℕ in atTop, ∀ b : Bool, ∀ e∈possible d s k b, value d k e < a := by
  filter_upwards [all_upper hd s 2 ha,loglog_top.eventually (eventually_gt_atTop 0)]
    with k hu hl b e he
  obtain ⟨T,he,hc,hh,rfl⟩ := he
  obtain ⟨A,hA,hk,hh⟩ := hu he hc hh {0,1} (by simp)
  exact (value_mono hl (minimum_le hk (hA (by simp)) (hA (by simp)) T b) d).trans_lt hh

theorem possible_fixed (hd : 1≤d) (hs : 2≤s) (hh : d≤s) :
    ∃ U : Finset (ℝ × ℝ),
      (∀ k b, Cartesian.leastExcess U k b ∈ possibleReal d s k b) ∧
      limitAt (liftTemplate U) d (s-1) := by
  obtain ⟨U,hc,hg,ht,hl⟩ := raised_coefficients hd hs hh (show s-1<s by omega)
  exact ⟨U,fun k b => ⟨U,ht,hc,hg,rfl⟩,hl⟩


end Free

end Levels

end ComplexGap

end Directions.Critical
