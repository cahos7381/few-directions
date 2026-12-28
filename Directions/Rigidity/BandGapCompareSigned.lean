module

public import Directions.Rigidity.BandGapCompareError

/-!
# The same separator controls the total mass and the reversed side
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {x y z a b : ℝ} {m g : ℝ → ℝ}

variable {l h d e : ℝ} {A B : Bool → ℝ → ℝ}


theorem signed_of_cross (hm : RegularMass (window γ v)) (hp : 0 < b)
    (ha : SideDensity γ v A a) (hb : SideDensity γ v B b)
    (hc : CrossWindow A B l h) (hl : 0 < l) (hh : 0 < h) :
    SignedSqueezes γ v l h (a/b) := by
  intro ε he
  have hu := ((right_density_error ha).sub (left_density_error hm hb hl)).eventually_lt_const
    (show 0-0 < ε*b by simpa only [sub_zero] using mul_pos he hp)
  have hd := ((left_density_error hm hb hh).sub (right_density_error ha)).eventually_lt_const
    (show 0-0 < ε*b by simpa only [sub_zero] using mul_pos he hp)
  filter_upwards [hm.pos,hc true,hu,hd] with r hr hx hu' hd'
  have h₁ : B false (l*r)/window γ v r ≤ A true r/window γ v r :=
    div_le_div_of_nonneg_right hx.1 hr.le
  have h₂ : A true r/window γ v r ≤ B false (h*r)/window γ v r :=
    div_le_div_of_nonneg_right hx.2 hr.le
  constructor <;> apply le_of_mul_le_mul_left _ hp <;>
    rw [mul_add,← mul_assoc b (a/b),mul_div_cancel₀ _ hp.ne'] <;> linarith

theorem witness_signed_ratio [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hf : LinearFloor (window γ v)) (hm : RegularMass (window γ v))
    (ht : BetweenWitness γ v l h) (hl : 0 < l) (hh : 0 < h) :
    ∃ d, upperRatio (window γ v) l ≤ d ∧ d ≤ lowerRatio (window γ v) h ∧
      SignedSqueezes γ v l h d := by
  obtain ⟨A,B,a,b,hp,ha,hb,hc⟩ := ht
  have h₁ := total_density hm.pos ha
  have h₂ := total_density hm.pos hb
  have hb' := density_pos_of_cross hf hm.mono hp h₁ h₂ hc hh
  have hd := squeeze_envelope hm (squeeze_of_cross hm.pos hb' h₁ h₂ hc hl hh)
  exact ⟨_,hd.1,hd.2,signed_of_cross hm hb' ha hb hc hl hh⟩

end BandGap

end Directions
