module

public import Directions.Conic.WireFacing

/-!
# Normalizing the heights without changing the filled interval
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {F G H D E : ℕ → ℝ} {α β γ δ u₁ u₂ : ℝ}
variable {Q R : ℕ → ℂ} {L J : ℂ → ℝ} {θ : Shade} {side : Bool}

def unit (J : ℂ → ℝ) (Q : ℕ → ℂ) (z : ℂ) := J z / dif (J ∘ Q) 96

theorem unit_gap (J : ℂ → ℝ) (Q : ℕ → ℂ) (i : ℕ) :
    dif (unit J Q ∘ Q) i=dif (J ∘ Q) i/dif (J ∘ Q) 96 := by
  simp only [dif,unit,Function.comp_apply,sub_div]

theorem normal_rise (hp : Climbs (J ∘ Q)) (hr : Rises (dif (J ∘ Q))) :
    Climbs (unit J Q ∘ Q) ∧ Rises (dif (unit J Q ∘ Q)) := by
  refine ⟨fun i hi => ?_,fun i j hij hj => ?_⟩
  · rw [unit_gap]
    exact div_pos (hp _ hi) (hp _ (by decide))
  rw [unit_gap,unit_gap]
  exact div_le_div_of_nonneg_right (hr i j hij hj) (hp _ (by decide)).le

theorem normal_reference (h : (∀ i≤192, 0<dif (J ∘ Q) i) ∨ (∀ i≤192, dif (J ∘ Q) i<0))
    (hr : Steady (dif (J ∘ Q))) :
    Climbs (unit J Q ∘ Q) ∧ Steady (dif (unit J Q ∘ Q)) := by
  rcases h with h|h
  · rcases hr with hr|hr
    · exact ⟨(normal_rise h hr).1,.inl (normal_rise h hr).2⟩
    refine ⟨fun i hi => ?_,.inr fun i j hij hj => ?_⟩
    · rw [unit_gap]; exact div_pos (h _ hi) (h _ (by decide))
    rw [unit_gap,unit_gap]
    exact div_le_div_of_nonneg_right (hr i j hij hj) (h _ (by decide)).le
  refine ⟨fun i hi => ?_,?_⟩
  · rw [unit_gap];exact div_pos_of_neg_of_neg (h _ hi) (h _ (by decide))
  rcases hr with hr|hr
  · right
    intro i j hij hj
    rw [unit_gap,unit_gap]
    exact div_le_div_of_nonpos_of_le (h _ (by decide)).le (hr i j hij hj)
  left
  intro i j hij hj
  rw [unit_gap,unit_gap]
  exact div_le_div_of_nonpos_of_le (h _ (by decide)).le (hr i j hij hj)

theorem unit_view (Q : ℕ → ℂ) (a b : ℝ) :
    unit (proj a b) Q = proj (a/dif (proj a b ∘ Q) 96) (b/dif (proj a b ∘ Q) 96) := by
  ext z
  simp only [unit,proj]
  ring

theorem unit_re (Q : ℕ → ℂ) : unit re Q=horizontal (Q 96) (Q 97) := by
  ext z
  change z.re/((Q 97).re-(Q 96).re)=_
  unfold horizontal proj
  ring

def Straight (F : ℕ → ℝ) :=
  ((∀ i≤192, 0<dif F i) ∨ (∀ i≤192, dif F i<0)) ∧ Steady (dif F)

theorem Straight.rev (h : Straight F) : Straight (reverseBlock F) := by
  refine ⟨?_,h.2.rev⟩
  rcases h.1 with h|h
  · right
    intro i hi
    rw [flip_gap _ hi]
    exact neg_neg_of_pos (h _ (by omega))
  left
  intro i hi
  rw [flip_gap _ hi]
  exact neg_pos.mpr (h _ (by omega))

end Wiring

end Directions
