module

public import Directions.Reduction.BandGapKernelPower
public import Directions.Reduction.LoomForecast
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Only linearly many ordered pairs meet a fixed finite set of slope cuts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Wiring Wiring.Sectors

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {L Q : ℕ} {T : Finset ℝ}
variable {e f : ℂ × ℂ}

/-- Blocks meeting a chosen finite list of slope cuts. -/
def cutBlocks (P : Finset ℂ) (L : ℕ) (T : Finset ℝ) :=
  T.image fun t => Grid.rank (slopeSet P) t / L

def cutPairs (P : Finset ℂ) (L : ℕ) (T : Finset ℝ) :=
  P.offDiag.filter fun e => groupOf P L e ∈ cutBlocks P L T

theorem cut_between (he : groupOf P L e ∉ cutBlocks P L T)
    (h : groupOf P L e = groupOf P L f) {t : ℝ} (ht : t ∈ T)
    (h₁ : slope e.1 e.2 ≤ t) (h₂ : t ≤ slope f.1 f.2) : False := by
  apply he
  refine mem_image.mpr ⟨t, ht, ?_⟩
  have hu : Grid.rank (slopeSet P) t / L ≤ groupOf P L f :=
    Nat.div_le_div_right (Grid.rank_mono _ h₂)
  have hl : groupOf P L e ≤ Grid.rank (slopeSet P) t / L :=
    Nat.div_le_div_right (Grid.rank_mono _ h₁)
  exact le_antisymm (hu.trans_eq h.symm) hl

theorem count_cut_pairs (hp : Regular P) (hl : 0 < L) (T : Finset ℝ) :
    (cutPairs P L T).card ≤ P.card * (T.card * L) := by
  have h : (cutPairs P L T).card ≤
      (P ×ˢ (cutBlocks P L T ×ˢ range L)).card := by
    apply card_le_card_of_injOn (fun e => (e.1, groupOf P L e, tick P e.1 e.2 % L))
    · intro e he
      obtain ⟨hmem, hg⟩ := mem_filter.mp he
      exact mem_product.mpr ⟨(mem_offDiag.mp hmem).1,
        mem_product.mpr ⟨hg, mem_range.mpr (Nat.mod_lt _ hl)⟩⟩
    intro e he f hf heq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj heq
    obtain ⟨hg,hr⟩ := Prod.mk.inj h₂
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp (mem_filter.mp he).1
    obtain ⟨hu,hv,hm⟩ := mem_offDiag.mp (mem_filter.mp hf).1
    have ht : tick P e.1 e.2 = tick P f.1 f.2 := by
      unfold groupOf at hg
      have hs := Nat.mod_add_div (tick P e.1 e.2) L
      rw [hr,hg,Nat.mod_add_div] at hs
      exact hs.symm
    have hE : Edge P (tick P f.1 f.2) e.1 e.2 := ⟨hx,hy,hn,ht⟩
    have hF : Edge P (tick P f.1 f.2) f.1 f.2 := ⟨hu,hv,hm,rfl⟩
    rw [h₁] at hE
    exact Prod.ext h₁ (hp.unique hE hF)
  rw [card_product, card_product, card_range] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ card_image_le))

end BandGap

end Directions
