module

public import Directions.Margin.Mantle27TorusTransport

/-!
# Counting the three sign exceptions and four power tests
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Frame

variable {A : Frame} {G : Probe} {S : Finset (ℂ × ℂ)} {x y : ℂ}

/-- No nontrivial sign change is a scalar multiple of this equation. -/
def Rigid (A : Frame) : Prop :=
  ∀ s t : ℂ, Sign s → Sign t → A.Agrees (A.base.scale A.r s t) → s = 1 ∧ t = 1

theorem torsion_bound {h : ℕ} (hh : 0 < h)
    (h₀ : A.R.eval 0 ≠ 0) (hr : A.Rigid)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2) (ha : Arcs S Prod.fst Prod.snd h) :
    S.card ≤ 11*A.price := by
  by_cases hn : A.F.Splits
  · have hb := Fibre.split_bound hh ha he hn
    unfold price
    omega
  have hx : ∀ p ∈ S, p.1 ≠ 0 := fun p hp => unit_ne (ha.left p hp)
  have hy : ∀ p ∈ S, p.2 ≠ 0 := fun p hp => unit_ne (ha.right p hp)
  let V (s t : ℂ) := S.filter (fun p => A.F.Holds (s*p.1) (t*p.2))
  have hv (s t : ℂ) (hs : Sign s) (ht : Sign t) (hne : ¬(s = 1 ∧ t = 1)) :
      (V s t).card ≤ A.price := by
    by_contra! hc
    apply hne
    apply hr s t hs ht
    exact linear (Probe.scale_valid _ (base_valid h₀) (base_zero h₀) hs.ne ht.ne)
      hn (fun p hp => he p (mem_filter.mp hp).1)
      (fun p hp => hy p (mem_filter.mp hp).1) hc
      (fun p hp => Probe.scale_iff.mpr (base_iff.mpr (mem_filter.mp hp).2))
  let W := V 1 (-1) ∪ V (-1) 1 ∪ V (-1) (-1)
  have hw : W.card ≤ 3*A.price := by
    have h₁ := hv 1 (-1) (.inl rfl) (.inr rfl) (by norm_num)
    have h₂ := hv (-1) 1 (.inr rfl) (.inl rfl) (by norm_num)
    have h₃ := hv (-1) (-1) (.inr rfl) (.inr rfl) (by norm_num)
    apply (card_union_le ..).trans
    have := card_union_le (V 1 (-1)) (V (-1) 1)
    omega
  have hsw : W ⊆ S := union_subset (union_subset (filter_subset ..) (filter_subset ..))
    (filter_subset ..)
  have hf : Free (S \ W) Prod.fst Prod.snd A.F.Holds := by
    intro p hp s t hs ht hg
    obtain ⟨hp,hpw⟩ := mem_sdiff.mp hp
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
    · exact ⟨rfl,rfl⟩
    · exact (hpw (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,hg⟩)))).elim
    · exact (hpw (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,hg⟩)))).elim
    exact (hpw (mem_union_right _ (mem_filter.mpr ⟨hp,hg⟩))).elim
  have hm : Moves (S \ W) Prod.fst Prod.snd A.F.Holds (2*A.price) :=
    moves h₀ hn (fun p hp => he p (sdiff_subset hp))
      (fun p hp => hx p (sdiff_subset hp)) (fun p hp => hy p (sdiff_subset hp)) hf
  obtain ⟨u,v,hu,hv,hsc⟩ := ha.scales
  have hb := hm.bound hf hh hu hv (fun p hp => hsc p (sdiff_subset hp))
  rw [card_sdiff_of_subset hsw] at hb
  omega

end Frame
end Directions.Biquad
