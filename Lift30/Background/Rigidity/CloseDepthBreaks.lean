module

public import Lift30.Background.Results.JamisonFourSweep

/-!
# Broken steps inject into the two sets of unmatched endpoints
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin


def breaks (S : Finset ℂ) (g : ℂ) := S.filter fun x => x*g∉S

theorem mem_breaks : x∈breaks S g ↔ x∈S ∧ x*g∉S := mem_filter

theorem breaks_bound (hu : UnitSet S) (s t : ℂ) :
    (breaks S (t/s)).card+tally S s+tally S t≤2*S.card := by
  let L := S.filter fun x => ¬ pairedAt S s x
  let R := S.filter fun x => ¬ pairedAt S t x
  have hs : breaks S (t/s)⊆L ∪ R.image (s/·) := by
    intro x hb
    obtain ⟨hx,hf⟩ := mem_breaks.mp hb
    by_cases hp : pairedAt S s x
    · obtain ⟨y,hy,-,rfl⟩ := hp
      have hz := unit_ne (hu _ hy)
      have hxz := unit_ne (hu _ hx)
      apply mem_union_right
      refine mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,?_⟩,mul_div_cancel_right₀ _ hz⟩
      rintro ⟨z,hz',-,rfl⟩
      apply hf
      rw [show x*(y*z/(x*y))=z by field_simp]
      exact hz'
    exact mem_union_left _ (mem_filter.mpr ⟨hx,hp⟩)
  have hl : tally S s+L.card=S.card := card_filter_add_card_filter_not ..
  have hr : tally S t+R.card=S.card := card_filter_add_card_filter_not ..
  have hc := (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_image_le _))
  omega

end Turn.Rim

end Directions
