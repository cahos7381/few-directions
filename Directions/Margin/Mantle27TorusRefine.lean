module

public import Directions.Margin.Mantle27TorusEightyEight

/-!
# Separate bounds for the three families of sign collisions
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

variable {A : Frame} {F : Fibre} {S : Finset (ℂ × ℂ)} {h : ℕ}

def signSet (F : Fibre) (S : Finset (ℂ × ℂ)) (s t : ℂ) :=
  S.filter (fun p => F.Holds (s*p.1) (t*p.2))

theorem sum_signs {n i j k : ℕ}
    (hx : (signSet F S (-1) 1).card ≤ i) (hy : (signSet F S 1 (-1)).card ≤ j)
    (hb : (signSet F S (-1) (-1)).card ≤ k)
    (hf : ∀ U ⊆ S, Free U Prod.fst Prod.snd F.Holds → U.card ≤ n) :
    S.card ≤ n+i+j+k := by
  let W := signSet F S (-1) 1 ∪ signSet F S 1 (-1) ∪ signSet F S (-1) (-1)
  have hw : W.card ≤ i+j+k := by
    apply (card_union_le ..).trans
    have := card_union_le (signSet F S (-1) 1) (signSet F S 1 (-1))
    omega
  have hsw : W ⊆ S := union_subset (union_subset (filter_subset ..) (filter_subset ..))
    (filter_subset ..)
  have hfree : Free (S \ W) Prod.fst Prod.snd F.Holds := by
    intro p hp s t hs ht hg
    obtain ⟨hp,hpw⟩ := mem_sdiff.mp hp
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
    · exact ⟨rfl,rfl⟩
    · exact (hpw (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,hg⟩)))).elim
    · exact (hpw (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,hg⟩)))).elim
    exact (hpw (mem_union_right _ (mem_filter.mpr ⟨hp,hg⟩))).elim
  have h₁ := hf (S \ W) sdiff_subset hfree
  rw [card_sdiff_of_subset hsw] at h₁
  omega

theorem Frame.signed_card (h₀ : A.R.eval 0 ≠ 0) (hr : A.Rigid)
    (hn : ¬ A.F.Splits) (he : ∀ p ∈ S, A.F.Holds p.1 p.2) (hy : ∀ p ∈ S, p.2 ≠ 0)
    {s t : ℂ} (hs : Sign s) (ht : Sign t) (hne : ¬ (s = 1 ∧ t = 1))
    (hg : ∀ p ∈ S, A.F.Holds (s*p.1) (t*p.2)) :
    S.card ≤ A.price := by
  by_contra! hc
  apply hne
  apply hr s t hs ht
  exact linear (Probe.scale_valid _ (base_valid h₀) (base_zero h₀) hs.ne ht.ne)
    hn he hy hc (fun p hp => Probe.scale_iff.mpr (base_iff.mpr (hg p hp)))

theorem Frame.sign_set_card (h₀ : A.R.eval 0 ≠ 0) (hr : A.Rigid)
    (hn : ¬ A.F.Splits) (he : ∀ p ∈ S, A.F.Holds p.1 p.2)
    (ha : Arcs S Prod.fst Prod.snd h)
    {s t : ℂ} (hs : Sign s) (ht : Sign t) (hne : ¬ (s = 1 ∧ t = 1)) :
    (signSet A.F S s t).card ≤ A.price :=
  signed_card h₀ hr hn (fun p hp => he p (mem_filter.mp hp).1)
    (fun p hp => unit_ne (ha.right p (mem_filter.mp hp).1)) hs ht hne
    (fun _ hp => (mem_filter.mp hp).2)

theorem Frame.free_card (hh : 0 < h) (h₀ : A.R.eval 0 ≠ 0) (hn : ¬ A.F.Splits)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2) (ha : Arcs S Prod.fst Prod.snd h)
    (hs : Free S Prod.fst Prod.snd A.F.Holds) : S.card ≤ 8*A.price := by
  have hm : Moves S Prod.fst Prod.snd A.F.Holds (2*A.price) := moves h₀ hn he
    (fun p hp => unit_ne (ha.left p hp)) (fun p hp => unit_ne (ha.right p hp)) hs
  obtain ⟨u,v,hu,hv,hsc⟩ := ha.scales
  have hb := hm.bound hs hh hu hv hsc
  omega

end Directions.Biquad
