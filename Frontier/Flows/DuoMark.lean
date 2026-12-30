/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoSpan
public import Frontier.Flows.DuoAnchors

/-!
# Concentration in a projection span forces almost every pair to be tagged
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

open Wiring Wiring.Sectors Observers
variable {P : Flow Ω} {ω : Ω} {C T k t J q H : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}
  {Z U W : Finset ℂ} {α : ℝ}

def markFactor (C q : ℕ) := 2*(q+1)*(3*(C+1))*(3*(C+1)+2)

theorem markFactor_pos (C q : ℕ) : 0 < markFactor C q := by unfold markFactor; positivity

theorem many_tags (hp : Set.InjOn Complex.re ↑Z) (hf : Full Z U) (hg : General U)
    (hi : Set.InjOn (level α) ↑Z) (hs : Span Z W α)
    (hw : W.card = 2*((C+1)*T)+1) (hk : k=markFactor C q)
    (hm : 10051*k*(W \ U).card < T) (ht : 10050*k < T)
    (ht' : 2*(5024*k)*t ≤ T) :
    t ≤ (picked Z U (5024*k)).card ∧ q*(2*(W \ marks Z U (5024*k)).card*W.card) < T^2 := by
  let A := 3*(C+1)
  let s := 2*(q+1)*A
  let M := marks Z U (5024*k)
  let m := (W \ M).card
  have hk₀ : 0 < k := hk.symm ▸ markFactor_pos C q
  have hT := Nat.zero_lt_of_lt ht
  have hw' : W.card ≤ A*T := by
    have h₁ := Nat.mul_le_mul_right T (show 1≤C+1 by omega)
    unfold A
    rw [mul_assoc]
    omega
  have hl := CapMarks.unmarked_span hp hf hg hk₀ hi hs
  have hm' : s*m < T := by
    apply Nat.lt_of_mul_lt_mul_right (a:=A+2)
    have hx : k = s*(A+2) := hk
    rw [mul_right_comm s,mul_comm T,←hx]
    change k*m ≤ W.card + 10051*k*(W \ U).card + 10050*k at hl
    rw [add_mul A]
    omega
  constructor
  · have hs₀ : 1 ≤ s := by change 0 < s;unfold s A; positivity
    have hm₁ : m < T := lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right m hs₀) hm'
    have hh : W.card ≤ m + M.card := by
      rw [←card_sdiff_add_card_inter W M]
      exact Nat.add_le_add le_rfl (card_le_card inter_subset_right)
    have hu : T ≤ M.card := by
      have hx : T ≤ (C+1)*T := by rw [add_mul,one_mul];omega
      omega
    exact Nat.le_of_mul_le_mul_left (ht'.trans (hu.trans
      (marks_le Z U (by positivity : 0<5024*k)))) (by positivity)
  change q*(2*m*W.card) < T^2
  calc
    _ ≤ (q+1)*(2*m*(A*T)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hw')
    _ = s*m*T := by unfold s;ring
    _ < T*T := Nat.mul_lt_mul_of_pos_right hm' hT
    _ = T^2 := by ring

theorem skip_span (hp : Set.InjOn Complex.re ↑Z) (hf : Full Z U) (hg : General U)
    (hi : Set.InjOn (level α) ↑Z) (hs : Span Z ((Tail.axis ((C+1)*T)).image Q) α)
    (hr : P.RayPlot ω J ((C+1)*T) Q D G)
    (hk : k=markFactor C q)
    (hm : 10051*k*((Tail.axis ((C+1)*T)).image Q \ U).card < T) (ht : 10050*k < T)
    (ht' : 2*(5024*k)*t ≤ T) :
    q*(P.skipped ω Q Z ((C+1)*T) T H (5024*k) t).card < T^2 := by
  let N := (C+1)*T
  let E := P.skipped ω Q Z N T H (5024*k) t
  let W := (Tail.axis N).image Q
  let L := W \ marks Z U (5024*k)
  have hw : W.card = 2*((C+1)*T)+1 :=
    (card_image_of_injOn hr.injective).trans (Tail.size_axis _)
  obtain ⟨he,hu⟩ := many_tags hp hf hg hi hs hw hk hm ht ht'
  have hb : E.image (paired Q) ⊆ L ×ˢ W ∪ W ×ˢ L := by
    intro v hv
    obtain ⟨⟨i,j⟩,hp',rfl⟩ := mem_image.mp hv
    obtain ⟨h₁,h₂,_⟩ := mem_filter.mp hp'
    obtain ⟨hi',hj'⟩ := mem_product.mp (mem_filter.mp h₁).1
    have h₃ : Q i ∈ W := mem_image_of_mem _ hi'
    have h₄ : Q j ∈ W := mem_image_of_mem _ hj'
    by_cases hm' : Q i ∈ marks Z U (5024*k)
    · have hn : Q j ∉ marks Z U (5024*k) := fun hh =>
        h₂ (CapMarks.mem_gpTagged.mpr ⟨U,hf,hg,he,hm',hh⟩)
      exact mem_union_right _ (mem_product.mpr ⟨h₃,mem_sdiff.mpr ⟨h₄,hn⟩⟩)
    exact mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨h₃,hm'⟩,h₄⟩)
  have hc := (card_le_card hb).trans (card_union_le ..)
  rw [card_image_of_injOn (hr.pair_inj (show E ⊆ P.exchanges ω N T from filter_subset ..)),
    card_product,card_product,mul_comm W.card,←two_mul,←mul_assoc] at hc
  exact (Nat.mul_le_mul_left q hc).trans_lt hu

end Flow

end Directions.BandGap.Lift.Rank.Wild
