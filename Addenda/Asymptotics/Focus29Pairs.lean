module

public import Addenda.Asymptotics.Focus29Clearance

/-!
# Microscopic complexity with no geometric side conditions

For each fixed direction ratio below two, apart from a vanishing
fraction of all pairs, a bounded interval around their slope contains
a robustly independent tuple of any prescribed size and height.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Classical

variable {c : ℝ} {q L : ℕ}

theorem all_normal (r : ℕ) (hl : 0 < L) (hc : c < 2) (hq : 0 < q) :
    ∃ M K N : ℕ, 0 < M ∧ 2 ≤ K ∧
    ∀ P : Finset ℂ, Wiring.Regular P → Isotropic P →
      N ≤ P.card → ((lines P).card:ℝ) ≤ c*P.card → ¬Chief P 2 →
      ∀ E ⊆ Sectors.pairs P, (∀ e ∈ E, ¬Good (slopeSet P) (angle e) r L M K) →
        q*E.card < P.card^2 := by
  have hq' : 0 < 2*q := by positivity
  obtain ⟨B,N,hB,h⟩ := clearance hc hq'
  obtain ⟨M,K,N',hM,hK,_,h'⟩ := relative r hl (show 2 ≤ 2 by decide) hB hq'
  refine ⟨M,K,N+N',hM,hK,fun P hp hi hn hm h₀ E he hf => ?_⟩
  obtain ⟨hb,hs⟩ := h P hp hi (by omega) hm h₀
  let F := E.filter (Long P B)
  have hF : F ⊆ E := filter_subset ..
  have hw := short_pairs hB hs ((sdiff_subset (s:=E) (t:=F)).trans he) (by
    intro e hx hh
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    exact hx' (mem_filter.mpr ⟨hx,hh⟩))
  have hm' : (lines P).card ≤ 2*P.card := by
    exact_mod_cast hm.trans (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg _))
  have hu := h' P hp hb (by omega) hm' h₀ F fun e hx =>
    ⟨(mem_filter.mp hx).2,hf e (hF hx)⟩
  linarith only [hu,hw,congrArg (q * ·) (card_sdiff_add_card_eq_card hF)]

theorem all_pairs (r : ℕ) (hl : 0 < L) (hc : c < 2) (hq : 0 < q) :
    ∃ M K N : ℕ, 0 < M ∧ 2 ≤ K ∧
    ∀ P : Finset ℂ, Wiring.Regular P →
      N ≤ P.card → ((lines P).card:ℝ) ≤ c*P.card → ¬Chief P 2 →
      ∀ E ⊆ Sectors.pairs P, (∀ e ∈ E, ¬Good (slopeSet P) (angle e) r L M K) →
        q*E.card < P.card^2 := by
  obtain ⟨M,K,N,hM,hK,h⟩ := all_normal r hl hc hq
  refine ⟨M,K,N+3,hM,hK,fun P hp hn hm h₀ E he hf => ?_⟩
  obtain ⟨F,u,v,ha⟩ := axes hp (by omega)
  let f (e : ℂ × ℂ) := (F e.1,F e.2)
  have hi : Function.Injective f := by
    intro e e' hh
    exact Prod.ext (F.injective (congrArg Prod.fst hh)) (F.injective (congrArg Prod.snd hh))
  have hh : (P.image F).card = P.card := card_image_of_injective _ F.injective
  rw [← card_image_of_injective E hi,← hh]
  apply h _ ha.graph.new ha.normal (by omega)
    (by rwa [ha.graph.count,hh]) (fun hh' => h₀ (ViewPencils.pull_chief F hh')) (E.image f)
  · apply image_subset_iff.mpr
    intro e hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (he hx)
    obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem F h₃,mem_image_of_mem F h₄⟩,
      ha.horizontal _ _ h₂⟩
  intro e hx hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (he hz)
  obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
  apply hf _ hz
  apply ha.good (slope_mem h₃ h₄ h₂)
  change Good _ (slope (F z.1) (F z.2)) _ _ _ _ at hg
  rwa [ha.graph.edge _ h₃ _ h₄ (ne_of_apply_ne _ h₂.ne)] at hg

end Directions.BandGap.Escape28.Clock.Focus
