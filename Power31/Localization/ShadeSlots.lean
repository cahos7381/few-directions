/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShelfGrowth
public import Frontier.Windows.CapMarksBound

/-!
# Projection segments become fully covered after sampling
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Wiring.Sectors Rank.Projection Angles Observers CapMarks
open _root_.Directions.BandGap.Lift.Duo
variable {Q T X Y A A₁ A₂ : Finset ℂ} {r : ℤ} {J F m l w : ℕ}
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


/-- A short interval in a projection ordering. -/
def segment (P : Finset ℂ) (i : ℕ) (r : ℤ) (J : ℕ) :=
  P.filter fun x => place P i x ∈ Ico r (r+J)

theorem segment_size (hc : Rank.Projection.Clean P) (i : ℕ) (r : ℤ) (J : ℕ) :
    (segment P i r J).card ≤ J := by
  have h : (segment P i r J).card ≤ (Ico r (r+J)).card :=
    card_le_card_of_injOn (place P i) (fun _ h => (mem_filter.mp h).2)
      ((SpanCount.order_inj hc _).mono (fun _ h => (mem_filter.mp h).1))
  simpa only [Int.card_Ico,add_sub_cancel_left,Int.toNat_natCast] using h

theorem full_restrict (hf : Full P X) (hq : Q ⊆ P) : Full Q (Q ∩ X) := by
  obtain ⟨z,hz,hX⟩ := hf.equation
  refine ⟨inter_subset_left,z,hz,?_⟩
  rw [hX]
  ext x
  simp only [Corners.locus,mem_inter,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hq h.1,h.2⟩⟩

theorem segment_span (hc : Rank.Projection.Clean P) (hq : Q ⊆ P)
    (i : ℕ) (r : ℤ) (J : ℕ) :
    ∃ α, Set.InjOn (level α) ↑Q ∧ Span Q (segment P i r J ∩ Q) α := by
  obtain ⟨α,h⟩ := Ungar.sep.ordered hc.sep i
  have he (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) (hl : level α x ≤ level α y) :
      place P i x ≤ place P i y :=
    le_of_not_gt fun hh => hl.not_gt
      ((h y (hq hy) x (hq hx)).mp ((SpanCount.order hc (hq hy) (hq hx)).mp hh))
  refine ⟨α,?_,inter_subset_right,?_⟩
  · intro x hx y hy hh
    exact SpanCount.order_inj hc i (hq hx) (hq hy)
      ((he _ hx _ hy hh.le).antisymm (he _ hy _ hx hh.ge))
  intro x hx y hy z hz h₁ h₂
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  obtain ⟨hy,hy'⟩ := mem_inter.mp hy
  have ha := mem_Ico.mp (mem_filter.mp hx).2
  have hb := mem_Ico.mp (mem_filter.mp hy).2
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨hq hz,mem_Ico.mpr
    ⟨ha.1.trans (he _ hx' _ hz h₁),(he _ hz _ hy' h₂).trans_lt hb.2⟩⟩,hz⟩

def ink (Q X : Finset ℂ) (J : ℕ) := marks Q (Q ∩ X) (5024*J)

theorem segment_ink (hc : Rank.Projection.Clean P) (hf : Full P X) (hq : Q ⊆ P)
    (hj : 0 < J) (h : segment P i r J ∩ Q = segment P i r J ∩ X) :
    ((segment P i r J ∩ X) \ ink Q X J).card ≤ 10051 := by
  obtain ⟨α,hi,hs⟩ := segment_span hc hq i r J
  rw [h] at hs
  have h₀ : segment P i r J ∩ X ⊆ Q ∩ X := subset_inter hs.sub inter_subset_right
  have he := CapMarks.unmarked_span_of_sep (hc.sep.mono (coe_subset.mpr hq))
    (full_restrict hf hq) hj hi hs
  rw [sdiff_eq_empty_iff_subset.mpr h₀,card_empty,mul_zero,add_zero] at he
  have hm := (card_le_card (inter_subset_left (s₁:=segment P i r J) (s₂:=X))).trans
    (segment_size hc i r J)
  apply Nat.le_of_mul_le_mul_left _ hj
  unfold ink
  omega

end Directions.BandGap.Lift.Shelves
