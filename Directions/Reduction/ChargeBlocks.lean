module

public import Directions.Reduction.ChargeObstruction

/-!
# No non-singleton separated blocks below the threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Charge

open Occupancy

variable {P V A B D C : Finset ℂ} {o a b c d e x y z u v : ℂ} {w M : ℂ → ℕ}

variable {F : ℂ → Finset ℂ}

theorem block_represents (hv : General V)
    (hs : ∀ x∈V, F x ⊆ P) (hc : ∀ x∈V, (F x).Nonempty)
    (hd : ∀ x∈V, ∀ y∈V, x ≠ y →
      Disjoint (convexHull ℝ (F x : Set ℂ)) (convexHull ℝ (F y : Set ℂ))) :
    represents P V (fun x => (F x).card) (spanCodes P V F) := by
  intro d hd' S h₁ h₂ h₃
  obtain ⟨x,hx,y,hy,hxy,rfl,rfl⟩ := pair_sites hv hd' h₁ h₂ h₃
  refine ⟨F x,hs x hx,F y,hs y hy,hc x hx,hc y hy,hd x hx y hy hxy,?_,?_⟩
  · rw [sum_pair hxy]
  intro e he
  refine mem_filter.mpr ⟨?_,x,hx,y,hy,hxy,rfl,he⟩
  obtain ⟨p,hp,q,hq,hpq,rfl⟩ := Third.mem_cross.mp he
  exact code_sub_mem (hs _ hx hp) (hs _ hy hq) hpq

theorem singleton_blocks (hg : General P) (hv : General V) (hn : 3 ≤ V.card)
    (hs : ∀ x∈V, F x ⊆ P) (hc : ∀ x∈V, (F x).Nonempty)
    (hd : ∀ x∈V, ∀ y∈V, x ≠ y →
      Disjoint (convexHull ℝ (F x : Set ℂ)) (convexHull ℝ (F y : Set ℂ)))
    (ha : Occupancy.apart V F) (he : P ⊆ V.biUnion F)
    (hm : 2*(lines P).card + 2 < 3*P.card) :
    ∀ x∈V, (F x).card = 1 := by
  have hn' : ¬Collinear ℝ (V : Set ℂ) := by
    obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp hn
    exact fun h => hv _ ha _ hb _ hc hab hac hbc
      (h.subset (Set.insert_subset ha (Set.insert_subset hb (Set.singleton_subset_iff.mpr hc))))
  have hp (x : ℂ) (hx : x∈V) : 1 ≤ (F x).card := card_pos.mpr (hc x hx)
  have h₁ := (card_le_card he).trans card_biUnion_le
  have h₂ := block_cover hg hv hn hs hc hd ha he
  have h₃ := total_range (span_disjoint P ha) (fun _ _ => filter_subset ..)
  rw [card_lines V] at h₂ h₃
  intro x hx
  by_cases hw : 2 ≤ (F x).card
  · have h := heavy_site hn' (represented hg (block_represents hv hs hc hd)) hp hx hw
    omega
  have := hp x hx
  omega

end Charge
end Directions
