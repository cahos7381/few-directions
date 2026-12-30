/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichMixed

/-!
# A normalized displacement theorem imposing only target restrictions
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

open Motion Dilations

variable {s₀ : ℂ → ℝ} {E : Finset (ℂ × ℂ)}

theorem from_target (hn : 0 < P.card) (hv : Valid s₀ X) (hx : X.card ≤ K*P.card)
    (hg : fewScales ((anchors X P U s₀ K).image (fromView s₀)) P.card C)
    (hu : U.card ≤ K*P.card) :
    P.card^3 ≤ ((C*(2*K^2))^4*(C*K)^2*K^3)*additive P := by
  obtain ⟨F,hf,hc,ht⟩ := hg
  let Y := F.image offset
  have hm : Y ⊆ anchors X P U s₀ K := by
    apply image_subset_iff.mpr
    intro g h
    obtain ⟨x,hx',rfl⟩ := mem_image.mp (hf h)
    rwa [fromView,move_offset]
  have hs : Y ⊆ X := hm.trans (filter_subset ..)
  have hi : Set.InjOn offset ↑F := by
    intro g hg h hh he
    obtain ⟨x,_,rfl⟩ := mem_image.mp (hf hg)
    obtain ⟨y,_,rfl⟩ := mem_image.mp (hf hh)
    rw [fromView,fromView,move_offset,move_offset] at he
    rw [he]
  have hl : Y.image s₀ ⊆ F.image scale := by
    apply image_subset_iff.mpr
    intro x hy
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨g,hg,?_⟩
    obtain ⟨x,hx',rfl⟩ := mem_image.mp (hf hg)
    rw [fromView,move_offset,move_scale (hv _ (mem_filter.mp hx').1)]
  rw [←card_image_of_injOn hi] at hc
  exact energy_two hn (fun _ h => hv _ (hs h)) hc ((card_le_card hs).trans hx)
    ((card_le_card hl).trans ht) (fun _ h => (mem_filter.mp (hm h)).2) hu

/-- The anchor set X may be highly degenerate. Only the target set P
needs to avoid concentrated lines and high additive energy. -/
theorem target_inverse (K : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {P X : Finset ℂ} {B : ℕ} {s : ℂ → ℝ} {E : Finset (ℂ × ℂ)},
      LineBound P B → X.card ≤ K*P.card → Valid s X → E ⊆ X ×ˢ P →
      P.card^2 ≤ K*E.card → (E.image (view s)).card ≤ K*P.card →
      P.card ≤ C*B ∨ P.card^3 ≤ C*additive P := by
  let t := 2*K+K+2*K^2+1
  have ht : 0 < t := Nat.succ_pos _
  obtain ⟨c,hc,h⟩ := target_slice t ht
  refine ⟨c+((c*(2*K^2))^4*(c*K)^2*K^3),by positivity,?_⟩
  intro P X B s E hb hx hv he hm hu
  rcases Nat.eq_zero_or_pos P.card with hn|hn
  · exact Or.inl (hn.le.trans (Nat.zero_le _))
  let U := E.image (view s)
  let G := (anchors X P U s K).image (fromView s)
  have h₁ : P.card ≤ t*G.card := by
    unfold G
    rw [card_image_of_injective _ (fromView_injective s)]
    exact (anchors_card hn hx hv he (Subset.refl _) hm).trans
      (Nat.mul_le_mul_right _ (by unfold t;omega))
  have h₂ : U.card ≤ t*P.card := hu.trans (Nat.mul_le_mul_right P.card (by unfold t;omega))
  have h₃ (g) (hg : g ∈ G) : P.card ≤ t*(domain P U g).card := by
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hg
    exact (mem_filter.mp hx').2.trans (Nat.mul_le_mul_right _ (by unfold t;omega))
  rcases h hb hn h₁ h₂ h₃ with hs | hs
  · exact Or.inr ((from_target hn hv hx hs hu).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))
  exact Or.inl (hs.trans (Nat.mul_le_mul_right B (Nat.le_add_right ..)))

theorem target_sparse (K : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {P X : Finset ℂ} {B : ℕ} {s : ℂ → ℝ} {E : Finset (ℂ × ℂ)},
      LineBound P B → C*B < P.card → LineBound.limit 2 C < P.card →
      Free P (tests C) → X.card ≤ K*P.card → Valid s X → E ⊆ X ×ˢ P →
      (E.image (view s)).card ≤ K*P.card → K*E.card < P.card^2 := by
  obtain ⟨C,hc,h⟩ := target_inverse K
  refine ⟨C,hc,?_⟩
  intro P X B s E hb hn ht hf hx hv he hu
  by_contra! hm
  exact (hf.sparse ht).not_ge ((h hb hx hv he hm hu).resolve_left hn.not_ge)

open Sift LineBound

/-- Only the target points of the five-direction records need to pass the
local line and ratio tests. The ambient drawing has no size restriction. -/
theorem target_frames (K : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {P X Q : Finset ℂ} {B : ℕ}
      {V : Finset Five} {s : ℂ → ℂ} {E : Finset (ℂ × ℂ)},
      LineBound P B → C*B < P.card → LineBound.limit 2 C < P.card →
      Free P (tests C) → X.card ≤ K*P.card → V.card ≤ K*P.card →
      E ⊆ X ×ˢ P → E ⊆ goodFrames Q V s → K*E.card < P.card^2 := by
  obtain ⟨C,hc,h⟩ := target_sparse K
  exact ⟨C,hc,fun hp hn ht hf hx hv he hg =>
    h hp hn ht hf hx (valid _ _) he
      (((card_le_card (image_mono _ hg)).trans (frame_dictionary ..)).trans hv)⟩

end Directions.BandGap.Lift.Rich
