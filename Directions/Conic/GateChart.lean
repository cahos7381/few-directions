module

public import Directions.Conic.JamisonClasses

/-!
# A stereographic test for adjacency of chord labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


def height (s z : ℂ) : ℝ := chart (-(z/s))

def Facing (B : Finset ℂ) (s t : ℂ) : Prop :=
  ∃ d : ℝ, d≠0 ∧ ∀ z∈B, z≠s → z≠t → d*height s t<d*height s z

theorem height_sub (hx : det x y≠0) (hy : det x z≠0) :
    height (code x) (code z)-height (code x) (code y)=
      normSq x*det y z/(det x y * det x z) := by
  rw [height,height,chart_quot hy,chart_quot hx,normSq_apply]
  field_simp
  unfold det
  ring

theorem chart_order (F : PlaneMap) (hab : a<b) {d : ℝ} (hc : d<a ∨ b<d) :
    let D := det (F.linear 1) (F.linear I)
    D*height (label F a) (label F b)<D*height (label F a) (label F d) := by
  have h₁ : det (vec F a) (vec F b)≠0 :=
    fun he => hab.ne (Turn.injective F ((code_eq_iff_det (vec_ne F a) (vec_ne F b)).mpr he))
  have h₂ : det (vec F a) (vec F d)≠0 := by
    intro e
    have := Turn.injective F ((code_eq_iff_det (vec_ne F a) (vec_ne F d)).mpr e)
    rcases hc with h|h <;> linarith
  have h (c : ℝ) : height (label F a) (label F c)=height (code (vec F a)) (code (vec F c)) := by
    rw [label_val,label_val,height,neg_div_neg_eq];rfl
  dsimp only
  rw [h,h,←sub_pos,←mul_sub,height_sub h₁ h₂,vec_det,vec_det,vec_det]
  rw [vec_det] at h₁
  have hz := (mul_ne_zero_iff.mp h₁).2
  have h₃ : 0<(d-b)/(d-a) := by
    rcases hc with hl|hl
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    exact div_pos (by linarith) (by linarith)
  have h₄ := mul_pos (div_pos (normSq_pos.mpr (vec_ne F a)) (sub_pos.mpr hab)) h₃
  apply lt_of_lt_of_eq h₄
  field_simp

end Turn.Shapes

end Directions
