/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleScale

/-!
# The finite angular witness and strict crossing bracket
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

def Close (L t j : ℕ) := t ≤ j+L ∧ j ≤ t+L

def Column (P : Finset ℂ) (L t j : ℕ) :=
  Close L t j ∧ j < (slopeSet P).card ∧ |tilt P j| ≤ 1

def Bracket (P : Finset ℂ) (L t : ℕ) (x u w : ℂ) :=
  ∃ i j, Column P L t i ∧ Column P L t j ∧
    level (tilt P i) (w-x) < -128*|level (tilt P i) (u-x)| ∧
    128*|level (tilt P j) (u-x)| < level (tilt P j) (w-x)

def Observer (P : Finset ℂ) (L t : ℕ) (x u y z : ℂ) :=
  z ∈ P ∧ x ≠ z ∧ y ≠ z ∧ tick P y z ≠ t ∧
    Close L t (tick P x z) ∧ Close L t (tick P y z) ∧ Bracket P L t x u z

def Witness (P : Finset ℂ) (L R : ℕ) (e : ℂ × ℂ) :=
  let x := e.1
  let y := e.2
  let t := tick P x y
  ∃ u ∈ P, x ≠ u ∧ Doubles P x u ∧ (tick P x u + R ≤ t ∨ t + R ≤ tick P x u) ∧
    Bracket P L t x u y ∧ ∃ z w, Observer P L t x u y z ∧ Observer P L t x u y w ∧
      tick P y z ≠ tick P y w

def witnesses (P : Finset ℂ) (L R : ℕ) := P.offDiag.filter (Witness P L R)

theorem tilt_rank (hj : j < (slopeSet P).card) :
    tilt P j ∈ slopeSet P ∧ Grid.rank (slopeSet P) (tilt P j) = j := by
  have h : ∃ s ∈ slopeSet P, Grid.rank (slopeSet P) s = j :=
    Escape28.Clock.at_rank _ _ hj
  rw [tilt,dite_eq_left h]
  exact h.choose_spec

theorem tilt_strict (hij : i < j) (hj : j < (slopeSet P).card) :
    tilt P i < tilt P j := by
  by_contra! hh
  have he := Grid.rank_mono (slopeSet P) hh
  rw [(tilt_rank hj).2,(tilt_rank (hij.trans hj)).2] at he
  omega

theorem bracket_between (hc : Rank.Projection.Clean P) (hp : p ∈ P) (hw : w ∈ P)
    (hi : Column P L t i) (hj : Column P L t j)
    (h₁ : level (tilt P i) (w-p) < 0) (h₂ : 0 < level (tilt P j) (w-p)) :
    p ≠ w ∧ Close L t (tick P p w) := by
  have h₁' : level (tilt P i) w < level (tilt P i) p := by
    simp only [level,Complex.sub_re,Complex.sub_im] at h₁ ⊢
    linarith
  have h₂' : level (tilt P j) p < level (tilt P j) w := by
    simp only [level,Complex.sub_re,Complex.sub_im] at h₂ ⊢
    linarith
  have hne : p ≠ w := ne_of_apply_ne _ h₂'.ne
  refine ⟨hne,?_⟩
  have hm := (Wiring.Edge.mem (P:=P) (i:=tick P p w) (p:=p) (q:=w) ⟨hp,hw,hne,rfl⟩)
  unfold Close tick
  rcases lt_or_gt_of_ne (hc.re_ne hp hw hne) with h|h
  · have ht := Grid.rank_strict hm ((level_lt_right h).2.mp h₁')
    have hs := Grid.rank_strict (tilt_rank hj.2.1).1 ((level_lt_right h).1.mp h₂')
    rw [(tilt_rank hi.2.1).2] at ht
    rw [(tilt_rank hj.2.1).2] at hs
    have := hi.1.2
    have := hj.1.1
    omega
  have ht' := (level_lt_right h).1.mp h₁'
  have hs' := (level_lt_right h).2.mp h₂'
  rw [slope_symm] at ht' hs'
  have ht := Grid.rank_strict (tilt_rank hi.2.1).1 ht'
  have hs := Grid.rank_strict hm hs'
  rw [(tilt_rank hi.2.1).2] at ht
  rw [(tilt_rank hj.2.1).2] at hs
  have := hi.1.1
  have := hj.1.2
  omega

theorem Bracket.cross (hb : Bracket P L t x u w) (hc : Rank.Projection.Clean P)
    (hp : p ∈ P) (hw : w ∈ P)
    (he : ∀ j, Column P L t j →
      |level (tilt P j) (p-x)| ≤ 128*|level (tilt P j) (u-x)|) :
    p ≠ w ∧ Close L t (tick P p w) := by
  obtain ⟨i,j,hi,hj,h₁,h₂⟩ := hb
  have eq (k : ℕ) : level (tilt P k) (w-p) =
      level (tilt P k) (w-x) - level (tilt P k) (p-x) := by
    simp only [level,Complex.sub_re,Complex.sub_im]
    ring
  refine bracket_between hc hp hw hi hj ?_ ?_
  · rw [eq]
    linarith only [h₁,(abs_le.mp (he i hi)).1]
  rw [eq]
  linarith only [h₂,(abs_le.mp (he j hj)).2]

end Directions.BandGap.Lift.Angles
