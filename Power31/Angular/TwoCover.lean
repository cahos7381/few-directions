/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.EntropyRanks

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {α : Type*} {F G : Finset α} {a m : α → ℕ} {M : ℕ}

def extent (a m : α → ℕ) (F : Finset α) := F.biUnion fun i => bar (a i) (m i)

theorem mem_extent {u : ℕ} :
    u ∈ extent a m F ↔ ∃ i ∈ F, u ∈ bar (a i) (m i) := mem_biUnion

theorem two_overlap (h : ∀ F' ⊆ F, extent a m F' = extent a m F → F.card ≤ F'.card) (u : ℕ) :
    (F.filter fun i => u ∈ bar (a i) (m i)).card ≤ 2 := by
  let S := F.filter fun i => u ∈ bar (a i) (m i)
  change S.card ≤ 2
  rcases S.eq_empty_or_nonempty with hs|hs
  · simp [hs]
  obtain ⟨L,hL,hℓ⟩ := exists_min_image S a hs
  obtain ⟨R,hR,hr⟩ := exists_max_image S (fun i => a i + m i) hs
  have hsub : S ⊆ {L,R} := by
    intro i hi
    by_contra hne
    simp only [mem_insert,mem_singleton,not_or] at hne
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    obtain ⟨hL₁,hL₂⟩ := mem_filter.mp hL
    obtain ⟨hR₁,hR₂⟩ := mem_filter.mp hR
    have h₀ : extent a m (F.erase i) = extent a m F := by
      ext x
      rw [mem_extent,mem_extent]
      refine ⟨fun ⟨j,hj,hx⟩ => ⟨j,(mem_erase.mp hj).2,hx⟩,?_⟩
      rintro ⟨j,hj,hx⟩
      by_cases e : j = i
      · subst j
        obtain ⟨hl,hu⟩ := mem_bar.mp hx
        rcases le_or_gt x u with hxu|hxu
        · exact ⟨L,mem_erase.mpr ⟨Ne.symm hne.1,hL₁⟩,mem_bar.mpr ⟨(hℓ i hi).trans hl,
            hxu.trans_lt (mem_bar.mp hL₂).2⟩⟩
        exact ⟨R,mem_erase.mpr ⟨Ne.symm hne.2,hR₁⟩,mem_bar.mpr
          ⟨(mem_bar.mp hR₂).1.trans hxu.le,hu.trans_le (hr i hi)⟩⟩
      exact ⟨j,mem_erase.mpr ⟨e,hj⟩,hx⟩
    exact (card_erase_lt_of_mem h₁).not_ge (h _ (erase_subset ..) h₀)
  exact (card_le_card hsub).trans (card_le_two ..)

theorem two_cover (F : Finset α) (a m : α → ℕ) :
    ∃ G ⊆ F, extent a m G = extent a m F ∧
      ∀ u : ℕ, (G.filter fun i => u ∈ bar (a i) (m i)).card ≤ 2 := by
  let Z := F.powerset.filter fun G => extent a m G = extent a m F
  obtain ⟨G,hG,hm⟩ := exists_min_image Z Finset.card (show Z.Nonempty from
    ⟨F,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,rfl⟩⟩)
  obtain ⟨hG,hv⟩ := mem_filter.mp hG
  have hg := mem_powerset.mp hG
  refine ⟨G,hg,hv,two_overlap ?_⟩
  intro H hH h
  exact hm _ (mem_filter.mpr ⟨mem_powerset.mpr (hH.trans hg),h.trans hv⟩)

/-- A rank whose every incident interval has controlled mean charge. -/
def RegularAt (M : ℕ) (g : ℕ → ℝ) (K : ℝ) (u : ℕ) : Prop :=
  ∀ a n, a+n ≤ M → u ∈ bar a n → ∑ i ∈ bar a n, g i ≤ K*n

def regulars (M : ℕ) (g : ℕ → ℝ) (K : ℝ) := (range M).filter (RegularAt M g K)

theorem maximal_rank (M : ℕ) (g : ℕ → ℝ) (hg : ∀ i ∈ range M, 0 ≤ g i)
    {K : ℝ} (hK : 0 ≤ K) :
    K * ((range M \ regulars M g K).card : ℝ) ≤ 2 * ∑ i ∈ range M, g i := by
  let F := (range (M+1) ×ˢ range (M+1)).filter fun z =>
    z.1 + z.2 ≤ M ∧ K*z.2 < ∑ i ∈ bar z.1 z.2, g i
  obtain ⟨G,hG,he,hc⟩ := two_cover F Prod.fst Prod.snd
  have hs : range M \ regulars M g K ⊆ extent Prod.fst Prod.snd G := by
    rw [he]
    intro u hu
    obtain ⟨hu,ht⟩ := mem_sdiff.mp hu
    have hn : ¬RegularAt M g K u := fun h => ht (mem_filter.mpr ⟨hu,h⟩)
    unfold RegularAt at hn
    push Not at hn
    obtain ⟨a,n,hm,hv,hb⟩ := hn
    exact mem_extent.mpr ⟨(a,n),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;omega)⟩,hm,hb⟩,hv⟩
  have hsub : ∀ z ∈ G, bar z.1 z.2 ⊆ range M :=
    fun z hz => bar_sub (mem_filter.mp (hG hz)).2.1
  have h₀ : (range M \ regulars M g K).card ≤ ∑ z ∈ G, z.2 := by
    refine (card_le_card hs).trans ?_
    unfold extent
    simpa using card_biUnion_le (s:=G) (t:=fun z => bar z.1 z.2)
  have h₁ : ((range M \ regulars M g K).card:ℝ) ≤ ∑ z ∈ G, (z.2 : ℝ) := by exact_mod_cast h₀
  refine (mul_le_mul_of_nonneg_left h₁ hK).trans ?_
  rw [mul_sum]
  refine le_trans (sum_le_sum fun z hz => (mem_filter.mp (hG hz)).2.2.le) ?_
  simpa using cover_sum G (fun z => bar z.1 z.2) hsub
    (k:=2) (fun u _ => hc u) g hg

end Directions.BandGap.Lift.Polar
