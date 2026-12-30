/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichViews

/-!
# A line or additive structure from a linear dictionary of normalized views
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

open Motion Dilations

variable {s₀ : ℂ → ℝ} {G : Finset Motion} {E : Finset (ℂ × ℂ)}

theorem from_motion (hn : 0 < P.card) (hv : Valid s₀ P)
    (hg : fewScales ((centers P U s₀ K).image (fromView s₀)) P.card C)
    (hu : U.card ≤ L*P.card) :
    P.card^3 ≤ ((C*(2*K))^2*L*C)*additive P := by
  obtain ⟨F,hf,hc,ht⟩ := hg
  let X := F.image offset
  have hm : X ⊆ centers P U s₀ K := by
    apply image_subset_iff.mpr
    intro g h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hf h)
    rwa [fromView,move_offset]
  have hs : X ⊆ P := hm.trans (filter_subset ..)
  have hi : Set.InjOn offset ↑F := by
    intro g hg h hh he
    obtain ⟨x,_,rfl⟩ := mem_image.mp (hf hg)
    obtain ⟨y,_,rfl⟩ := mem_image.mp (hf hh)
    rw [fromView,fromView,move_offset,move_offset] at he
    rw [he]
  have hl : X.image s₀ ⊆ F.image scale := by
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨g,hg,?_⟩
    obtain ⟨x,hx',rfl⟩ := mem_image.mp (hf hg)
    rw [fromView,move_offset,move_scale (hv _ (mem_filter.mp hx').1)]
  rw [←card_image_of_injOn hi] at hc
  exact heavy_views hn hv hs hc ((card_le_card hl).trans ht)
    (fun _ h => (mem_filter.mp (hm h)).2) hu

/-- No fixed line bound is assumed. If a positive fraction of the
normalized displacement vectors take only linearly many values, then the
set has a positive collinear fraction or positive normalized energy. -/
theorem inverse (K L : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {P : Finset ℂ} {B : ℕ} {s : ℂ → ℝ} {E : Finset (ℂ × ℂ)},
      LineBound P B → Valid s P → E ⊆ P ×ˢ P →
      P.card^2 ≤ K*E.card → (E.image (view s)).card ≤ L*P.card →
      P.card ≤ C*B ∨ P.card^3 ≤ C*additive P := by
  let k := K+1
  let l := L+1
  have hk : 0 < k := Nat.succ_pos _
  have hl : 0 < l := Nat.succ_pos _
  obtain ⟨c,hc,h⟩ := slice_rich (2*k) l (by positivity) hl
  refine ⟨c+(c*(2*k))^2*l*c,by positivity,?_⟩
  intro P B s E hb hv he hm hu
  rcases Nat.eq_zero_or_pos P.card with hn|hn
  · exact Or.inl (hn.le.trans (Nat.zero_le _))
  let U := E.image (view s)
  let G := (centers P U s k).image (fromView s)
  have h₁ : P.card ≤ 2*k*G.card := by
    unfold G
    rw [card_image_of_injective _ (fromView_injective s)]
    exact center_count hn hv he (Subset.refl _) (hm.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  have h₂ : U.card ≤ l*P.card := hu.trans (Nat.mul_le_mul_right P.card (Nat.le_succ _))
  have h₃ : G.image offset ⊆ P := by
    apply image_subset_iff.mpr
    intro g hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    rw [fromView,move_offset]
    exact (mem_filter.mp hx).1
  have h₄ : Set.InjOn offset ↑G := by
    intro g hg f hf h'
    obtain ⟨x,_,rfl⟩ := mem_image.mp hg
    obtain ⟨y,_,rfl⟩ := mem_image.mp hf
    rw [fromView,fromView,move_offset,move_offset] at h'
    rw [h']
  have h₅ (g) (hg : g ∈ G) : P.card ≤ 2*k*(domain P U g).card := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    exact (mem_filter.mp hx).2
  rcases h hb h₄ h₃ h₁ h₂ h₅ with hs | hs
  · exact Or.inr ((from_motion hn hv hs h₂).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))
  exact Or.inl (hs.trans (Nat.mul_le_mul_right B (Nat.le_add_right ..)))

/-- A finite list of rational exclusions and a sufficiently small relative
line bound give the local sparsity conclusion. -/
theorem local_sparse (K L : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {P : Finset ℂ} {B : ℕ} {s : ℂ → ℝ} {E : Finset (ℂ × ℂ)},
      LineBound P B → C*B < P.card → LineBound.limit 2 C < P.card →
      Free P (tests C) → Valid s P → E ⊆ P ×ˢ P →
      (E.image (view s)).card ≤ L*P.card → K*E.card < P.card^2 := by
  obtain ⟨C,hc,h⟩ := inverse K L
  refine ⟨C,hc,?_⟩
  intro P B s E hb hn ht hf hv he hu
  by_contra! hm
  exact (hf.sparse ht).not_ge ((h hb hv he hm hu).resolve_left hn.not_ge)

/-- A single polynomial line threshold suffices for the global bound. -/
theorem power_sparse (K L : ℕ) :
    ∃ M : ℕ, ∀ {P : Finset ℂ} {B : ℕ} {s : ℂ → ℝ} {E : Finset (ℂ × ℂ)},
      LineBound P B → (B+1)^M < P.card → Valid s P → E ⊆ P ×ˢ P →
      (E.image (view s)).card ≤ L*P.card → K*E.card < P.card^2 := by
  obtain ⟨C,_,h⟩ := inverse K L
  refine ⟨C+1+power C,?_⟩
  intro P B s E hb hn hv he hu
  by_contra! hm
  have hp : 0 < P.card := (Nat.zero_le _).trans_lt hn
  have hB := line_positive (card_pos.mp hp) hb
  apply hn.not_ge
  rcases h hb hv he hm hu with h'|h'
  · apply h'.trans
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < B+1) (Nat.le_add_right ..))
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
      (Nat.le_succ _)
  exact (energy_power hb h').trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..))

end Directions.BandGap.Lift.Rich
