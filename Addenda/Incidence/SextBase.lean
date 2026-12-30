module

public import Directions.Occupancy.Shapes
public import Directions.Occupancy.Coordinates

/-!
# The six-point family just outside the range of uniform finiteness
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sext

open scoped Classical
variable {P Q : Finset ℂ} {x y z : ℂ} {t : ℝ}

def sq : Finset ℂ := {⟨1,1⟩,⟨1,-1⟩,⟨-1,1⟩,⟨-1,-1⟩}

def family (t : ℝ) : Finset ℂ := insert (t:ℂ) (insert (-(t:ℂ)) sq)

theorem sq_no (t : ℝ) : (t:ℂ)∉sq := by
  simp [sq,Complex.ext_iff]

theorem sq_card : sq.card=4 := by
  unfold sq
  repeat rw [card_insert_of_notMem (by simp [Complex.ext_iff]; norm_num)]
  simp

theorem six (ht : 0<t) : (family t).card=6 := by
  have he : (t:ℂ)≠-(t:ℂ) := by
    intro h
    have := congrArg Complex.re h
    simp only [neg_re,ofReal_re] at this
    linarith
  have h₁ : -(t:ℂ)∉sq := by rw [←ofReal_neg]; exact sq_no _
  have h₂ : (t:ℂ)∉insert (-(t:ℂ)) sq := by simp [he,sq_no]
  rw [family,card_insert_of_notMem h₂,card_insert_of_notMem h₁,sq_card]

theorem extend (hp : General P)
    (ht : ∀ a∈P, ∀ b∈P, a≠b → turn a b x≠0) : General (insert x P) := by
  intro a ha b hb c hc hab hac hbc h
  have he (p) (hp : p∈P) (q) (hq : q∈P) (hpq : p≠q) (hpx : p≠x) :
      ¬Collinear ℝ ({p,q,x} : Set ℂ) :=
    fun h₀ => ht p hp q hq hpq ((collinear_iff_turn hpq hpx).mp h₀)
  simp only [mem_insert] at ha hb hc
  rcases ha with rfl|ha <;> rcases hb with rfl|hb <;> rcases hc with rfl|hc <;> try contradiction
  · apply he b hb c hc hbc hab.symm
    rwa [show ({b,c,a} : Set ℂ) = {a,b,c} by ext1; simp;tauto]
  · apply he a ha c hc hac hab
    rwa [show ({a,c,b} : Set ℂ) = {a,b,c} by ext1; simp;tauto]
  · exact he a ha b hb hab hac h
  exact hp _ ha _ hb _ hc hab hac hbc h

end Sext

end Directions
