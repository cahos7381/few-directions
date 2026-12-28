module

public import Directions.Conic.CompassBand

/-!
# Local maxima and minima really do expose the proposed chords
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

namespace Wraps
variable (o : Wraps A c g k)
include o

theorem maximum (hr : 1≤r) (hl : r≤k) (h : High g k r) : Near A c (c*g^r) := by
  apply near_of_max o.unit o.mid (o.pos _ hl) (o.off hr hl).symm
  intro z hz he
  obtain ⟨i,hi,hz'⟩ := o.covers _ hz
  have hp : 1≤ i := by
    by_contra hh
    have h₁ : i=0 := by omega
    rcases hz' with hv|hv <;> simp [h₁,he] at hv
  have hh : (g^i).re≤(g^r).re := by
    by_cases h₁ : i=r
    · rw [h₁]
    exact (h _ hp hi h₁).le
  rcases hz' with rfl|rfl <;>
    simpa only [mul_div_cancel_left₀ _ o.nz,conj_re] using hh

theorem minimum (hk : 1≤k) :
    Near A (c*g) (c*conj g) ↔ Low g k := by
  have ht : g≠conj g := by
    simpa only [pow_one] using o.sep.conj_ne o.gen (i:=1) (j:=1) (by omega) (by omega)
  rw [symmetric_near o.unit o.mid o.gen ht]
  constructor
  · intro h i hi he
    have h₁ : c*g^i≠c*g := fun e => he (o.sep.inj (unit_ne o.gen) (by omega)
      (by omega) (by rw [pow_one];exact mul_left_cancel₀ o.nz e))
    have h₂ : c*g^i≠c*conj g := by
      intro e
      apply o.sep.conj_ne o.gen (i:=i) (j:=1) (by omega) (by omega)
      rw [pow_one];exact mul_left_cancel₀ o.nz e
    simpa only [mul_div_cancel_left₀ _ o.nz] using h _ (o.pos i hi) h₁ h₂
  intro h z hz h₁ h₂
  obtain ⟨i,hi,hz'⟩ := o.covers _ hz
  have he : i≠1 := by
    rintro rfl
    rw [pow_one] at hz'
    exact (hz'.resolve_left h₁) |> h₂
  rcases hz' with rfl|rfl <;>
    simpa only [mul_div_cancel_left₀ _ o.nz,conj_re] using h i hi he

end Wraps

end Turn.Shapes

end Directions
