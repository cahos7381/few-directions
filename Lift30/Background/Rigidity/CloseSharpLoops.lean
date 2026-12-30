module

public import Lift30.Background.Rigidity.CloseSharpMirror

/-!
# Separating diagonal pairs from genuinely missing partners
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

open Turn.Neck Turn.Run


def loops (S : Finset ℂ) (s : ℂ) := S.filter fun x => x^2=s
def misses (S : Finset ℂ) (s : ℂ) := S.filter fun x => s/x∉S

theorem loop_le_two (S : Finset ℂ) (s : ℂ) : (loops S s).card≤2 := by
  by_cases h : (loops S s).Nonempty
  · obtain ⟨x,hx⟩ := h
    have hs : loops S s ⊆ {x,-x} := by
      intro y hy
      rw [mem_insert,mem_singleton]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm)
    exact (card_le_card hs).trans (card_le_two)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty];omega

theorem loop_loss (hu : UnitSet S) (s : ℂ) :
    S.card≤tally S s+(misses S s).card+(loops S s).card := by
  have hs : S⊆S.filter (pairedAt S s) ∪ misses S s ∪ loops S s := by
    intro x hx
    have hz := unit_ne (hu _ hx)
    by_cases h : s/x∈S
    · by_cases he : x=s/x
      · apply mem_union_right
        apply mem_filter.mpr
        exact ⟨hx,by rw [sq,←eq_div_iff hz];exact he⟩
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨hx,_,h,he,mul_div_cancel₀ s hz⟩))
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,h⟩))
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))

theorem misses_step (hu : UnitSet S) (h : ∀ x∈S, s/x∈S) (g : ℂ) :
    (misses S (s*g)).card ≤ (breaks S g).card := by
  have hf : misses S (s*g)⊆(breaks S g).image (s/·) := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    have hz := unit_ne (hu _ (h x ha))
    have hs : s≠0 := by intro e;apply hz;rw [e,zero_div]
    rw [mul_div_right_comm] at hb
    exact mem_image.mpr ⟨_,mem_breaks.mpr ⟨h x ha,hb⟩,div_div_cancel₀ hs⟩
  exact (card_le_card hf).trans card_image_le

theorem no_misses (h : ∀ x∈S, s/x∈S) : (misses S s).card=0 := by
  apply card_eq_zero.mpr
  exact eq_empty_of_forall_notMem fun x hx => (mem_filter.mp hx).2 (h _ (mem_filter.mp hx).1)

end Turn.Rim

end Directions
