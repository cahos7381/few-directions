module

public import Addenda.Asymptotics.Burst29Windows

/-!
# One fixed neighborhood is enough

The scale is unrestricted below and is at most B times the number of
points. At a marked center we count all nearby labels, including unused
neighbors and the center itself.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Burst

open scoped Classical

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {x y z : ℂ}
    {μ d : ℝ} {B D H A L R T k q n M K i j : ℕ}

theorem dense_subfamily (hp : Wiring.Regular P) (hm : (lines P).card ≤ D*P.card)
    (hD : 0 < D) (q : ℕ) (hμ : 0 < μ) (he : E ⊆ Sectors.pairs P)
    (hh : ∀ e ∈ E, Light (slopeSet P) H μ (angle e)) :
    ∃ F ⊆ E, 2*q*E.card ≤ 2*q*F.card+P.card^2 ∧
      ∀ e ∈ F, Density (slopeSet P) (4*q*D*H) μ (angle e) := by
  let S := slopeSet P
  let U := S.filter fun d => Light S H μ d ∧ ¬ Density S (4*q*D*H) μ d
  have hc : S.card ≤ D*P.card := by
    rw [card_lines] at hm
    exact card_image_le.trans hm
  have hu : 2*q*U.card ≤ P.card := by
    have h := (few_low hμ H (4*q*D) S).trans (Nat.mul_le_mul_left 2 hc)
    change 4*q*D*U.card ≤ _ at h
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*D by positivity)
    linarith only [h]
  let G := E.filter fun e => angle e ∈ U
  have hg : G ⊆ E := filter_subset ..
  have hv : G.card ≤ P.card*(U.image (rank S)).card :=
    bounded_ticks hp (hg.trans he) (fun _ h => mem_image_of_mem _ (mem_filter.mp h).2)
  have hw : 2*q*G.card ≤ P.card^2 := by
    have ht := hv.trans (Nat.mul_le_mul_left _ card_image_le)
    linarith only [Nat.mul_le_mul_left (2*q) ht,Nat.mul_le_mul_left P.card hu]
  refine ⟨E \ G,sdiff_subset,?_,?_⟩
  · linarith only [hw,congrArg (2*q * ·) (card_sdiff_add_card_eq_card hg)]
  intro e hx
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (he hx)
  obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
  by_contra h
  exact hx' (mem_filter.mpr ⟨hx,mem_filter.mpr ⟨slope_mem h₃ h₄ h₂,hh _ hx,h⟩⟩)

theorem few_light (α : Type) [Fintype α] (H : ℕ) (hd : 2 ≤ D) (hb : 0 < B) (hq : 0 < q) :
    ∃ M K N : ℕ, 0 < M ∧ 2 ≤ K ∧
    ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B →
      N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ μ : ℝ, 0 < μ → μ ≤ B*(P.card:ℝ) →
      ∀ E : Finset (ℂ × ℂ), (∀ e ∈ E, Long P B e ∧ |angle e| ≤ B ∧
        Light (slopeSet P) H μ (angle e) ∧ ∃ g : α → ℝ, Covers (slopeSet P) g K M μ (angle e)) →
        q*E.card < P.card^2 := by
  obtain ⟨M,K,N,hr,hk,h⟩ := few_covers α (4*q*D*H) hd hb (show 0 < 2*q by positivity)
  refine ⟨M,K,N,hr,hk,fun P hp hP hn hm hc μ hμ hμ' E he => ?_⟩
  obtain ⟨F,hF,hw,hf⟩ := dense_subfamily hp hm (by omega) q hμ
    (fun e hx => (he e hx).1.mem) (fun e hx => (he e hx).2.2.1)
  have hu := h P hp hP hn hm hc μ hμ hμ' F (fun e hx => ⟨(he e (hF hx)).1,
    (he e (hF hx)).2.1,hf e hx,(he e (hF hx)).2.2.2⟩)
  linarith only [hw,hu]

end Directions.BandGap.Escape28.Clock.Burst
