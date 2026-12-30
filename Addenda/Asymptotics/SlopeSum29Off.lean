module

public import Addenda.Asymptotics.SlopeSum29Long

/-!
# Additive expansion in the absence of a principal conic

Whitening preserves the cardinal bound for mixed sums. In the
normalized axes a positive proportion of pairs are long whenever
the direction ratio stays strictly below two.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.SlopeSum

open scoped Classical Pointwise

open BandGap.Escape28.Clock BandGap.Escape28.Clock.Focus

variable {S T A B U V X Y F : Finset ℝ} {x y a b t u v g : ℝ}
    {L K M N n r q C H R i j : ℕ}


variable {P : Finset ℂ} {c : ℝ}

theorem many_labels (hp : Wiring.Regular P) (hn : 2 ≤ P.card) :
    P.card ≤ 4*(slopeSet P).card := by
  have hh := bounded_ticks (E:=Sectors.pairs P) (I:=range (slopeSet P).card)
    hp (Subset.refl _) (by
      intro e he
      obtain ⟨h₁,h₂⟩ := mem_filter.mp he
      obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
      exact mem_range.mpr (rank_lt (slope_mem h₃ h₄ h₂)))
  rw [card_range] at hh
  apply Nat.le_of_mul_le_mul_left (c:=P.card) _ (by omega)
  linarith only [pair_mass hp hn,Nat.mul_le_mul_left 4 hh]

theorem transfer {F : PlaneMap} (h : Axes P F u v) (T : Finset ℝ) :
    ∃ U : Finset ℝ, U.card = T.card ∧
      (slopeSet (P.image F)+U).card ≤ (slopeSet P+T).card := by
  refine ⟨T.image (u*·),card_image_of_injective _ (fun _ _ he =>
    mul_left_cancel₀ h.positive.ne' he),?_⟩
  rw [h.graph.slopes]
  apply le_trans _ (card_image_le (s:=slopeSet P+T) (f:=fun d => u*(d-v)))
  apply card_le_card
  intro d hd
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hd
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨s+t,add_mem_add hs ht,by ring⟩

theorem more_normal (hc : c < 2) (hK : 4 ≤ K) :
    ∃ N : ℕ, ∀ P : Finset ℂ, Wiring.Regular P → BandGap.Isotropic P → N ≤ P.card →
      ((lines P).card:ℝ) ≤ c*P.card → ¬Chief P 2 →
      ∀ T : Finset ℝ, P.card ≤ K*T.card →
        K*P.card < (slopeSet P+T).card := by
  obtain ⟨B,N,hB,h⟩ := clearance hc (show 0 < 8 by decide)
  have hc' : 0 < strength K := by unfold strength; omega
  obtain ⟨N',h'⟩ := SlopeSum.obstruction (show 2 ≤ 2 by decide) hB hc'
    (show 0 < 8 by decide)
  refine ⟨N+N'+2,fun P hp hi hn hm h₀ T ht => ?_⟩
  have hn₂ : 2 ≤ P.card := by omega
  obtain ⟨hb,hs⟩ := h P hp hi (by omega) hm h₀
  by_contra! he
  obtain ⟨Y,F,hf⟩ := prepared (show 0 < P.card by omega)
    ((many_labels hp hn₂).trans (Nat.mul_le_mul_right _ hK)) ht he
  let E := (Sectors.pairs P).filter (Long P B)
  have hh : E ⊆ Sectors.pairs P := filter_subset ..
  have hl := short_pairs hB hs (E:=Sectors.pairs P \ E) sdiff_subset (by
    intro e hx hr
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    exact hx' (mem_filter.mpr ⟨hx,hr⟩))
  have hm' : (lines P).card ≤ 2*P.card := by
    exact_mod_cast hm.trans (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg _))
  have hu := h' P hp hb (by omega) hm' h₀ Y F hf E (fun _ h => (mem_filter.mp h).2)
  linarith only [hl,hu,pair_mass hp hn₂,card_sdiff_add_card_eq_card hh]

theorem more (hc : c < 2) (hK : 4 ≤ K) :
    ∃ N : ℕ, ∀ P : Finset ℂ, Wiring.Regular P → N ≤ P.card →
      ((lines P).card:ℝ) ≤ c*P.card → ¬Chief P 2 →
      ∀ T : Finset ℝ, P.card ≤ K*T.card →
        K*P.card < (slopeSet P+T).card := by
  obtain ⟨N,h⟩ := more_normal hc hK
  refine ⟨N+3,fun P hp hn hm h₀ T ht => ?_⟩
  obtain ⟨F,u,v,hf⟩ := axes hp (by omega)
  obtain ⟨U,hu,hh⟩ := transfer hf T
  have hw := card_image_of_injective P F.injective
  have hs := h _ hf.graph.new hf.normal (by rw [hw]; omega)
    (by rwa [hf.graph.count,hw]) (fun h => h₀ (ViewPencils.pull_chief F h))
    U (by rwa [hw,hu])
  rw [hw] at hs
  exact hs.trans_le hh

end Directions.SlopeSum
