module

public import Directions.Reduction.OccupancyWeighted

/-!
# A factor two at sites without collinear triples
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

variable {w M : ℂ → ℕ} {r t : ℕ}

/-- A stronger input, valid if all triples are noncollinear. -/
def fullCount (V : Finset ℂ) : Prop :=
  ∀ S ⊆ V, ¬Collinear ℝ (S : Set ℂ) → S.card ≤ (codes S).card

theorem general_full (hg : General V) : fullCount V := by
  intro S hs hn
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,-⟩ := heavy_triangle hn (fun _ => 1)
  have hh : 3 ≤ S.card := two_lt_card.mpr ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩
  have hi := identity (hg.mono hs) (Subset.rfl : S ⊆ S) hh
  rw [card_lines] at hi
  exact Nat.le_of_mul_le_mul_right (show S.card*(S.card-2) ≤ (codes S).card*(S.card-2) by omega)
    (by omega)

theorem low_full (hm : capacity V w M) (hu : fullCount V)
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hab : a ≠ b) (hac : a ≠ c) (ht : turn a b c ≠ 0)
    (h₁ : w c ≤ w a) (h₂ : w c ≤ w b) :
    2*(∑ x∈V, min (w x) (w c)) ≤ ∑ d∈codes V, min (M d) (2*w c) := by
  have hf (t : ℕ) (ht' : t ∈ range (w c)) :
      (layer V w t).card ≤ (codes (layer V w t)).card := by
    have hh := mem_range.mp ht'
    apply hu _ (filter_subset ..)
    intro h
    apply ht
    apply (collinear_iff_turn hab hac).mp
    refine h.subset (Set.insert_subset (mem_filter.mpr ⟨ha,hh.trans_le h₁⟩) ?_)
    exact Set.insert_subset (mem_filter.mpr ⟨hb,hh.trans_le h₂⟩)
      (Set.singleton_subset_iff.mpr (mem_filter.mpr ⟨hc,hh⟩))
  have h := sum_le_sum hf
  rw [layer_sum] at h
  exact (Nat.mul_le_mul_left 2 h).trans (layer_budget hm (w c))

theorem weighted_full (hn : ¬Collinear ℝ (V : Set ℂ)) (hu : fullCount V)
    (hm : capacity V w M) : 2*(∑ x∈V, w x) ≤ ∑ d∈codes V, M d := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,_,ht,h₁,h₂,hh⟩ := heavy_triangle hn w
  have hl := low_full hm hu ha hb hc hab hac ht h₁ h₂
  have hr := high hm ha hb hc hab ht h₁ h₂ hh
  have hp := parts V w (w c)
  have hq := parts (codes V) M (2*w c)
  omega

theorem weighted_general (hg : General V) (hn : 3 ≤ V.card) (hm : capacity V w M) :
    2*(∑ x∈V, w x) ≤ ∑ d∈codes V, M d := by
  refine weighted_full ?_ (general_full hg) hm
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp hn
  intro h
  exact hg _ ha _ hb _ hc hab hac hbc
    (h.subset (Set.insert_subset ha (Set.insert_subset hb (Set.singleton_subset_iff.mpr hc))))

end Occupancy
end Directions
