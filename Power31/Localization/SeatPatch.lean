/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatCover

/-!
# Quantitative product patches and transposition
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver.Selection

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F G Z U₀ V₀ : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J B W I b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Angles Shelves
variable {α β : Type*} {z : ℂ} {r₀ w₀ : ℝ} {p₀ : ℂ → ℝ}

theorem transpose_patch (h : Patch P X Y C) : Patch P Y X C := by
  refine ⟨h.right,h.left,h.nonemptyY,h.nonemptyX,?_,?_,?_,?_⟩
  · obtain ⟨r,hr,h⟩ := h.separated
    refine ⟨-r,neg_ne_zero.mpr hr,fun y hy x hx => ?_⟩
    rw [←neg_div_neg_eq,neg_neg,neg_sub]
    exact h _ hx _ hy
  · rw [max_comm,min_comm]
    exact h.sizes
  · rw [min_comm]
    exact h.large
  intro y hy x hx v hv u hu
  rw [tick_symm P y x,tick_symm P v u,min_comm]
  exact h.ordinal _ hx _ hy _ hu _ hv

namespace Geometry

variable (h : Geometry P F K) {c₁ : ℤ × ℤ}

theorem span (he : e ∈ h.product c₁) (hf : f ∈ h.product c₁) :
    time P e ≤ time P f + (h.labels c₁).card := by
  have hb := mem_range.mp (mem_filter.mp (h.owns_time he)).1
  have hh : Finset.Icc (time P f) (time P e) ⊆ h.labels c₁ := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (h₂.trans_lt hb),⟨f,hf,h₁⟩,e,he,h₂⟩
  have hh' := card_le_card hh
  rw [Nat.card_Icc] at hh'
  omega

theorem patch (hc : C^2 ≤ M) (hk : c₁ ∈ h.grid) (hf : h.Fit C c₁) :
    Patch P (h.xs c₁.1) (h.ys c₁.2) M := by
  have h₁ := (Nat.le_self_pow (by decide : 2 ≠ 0) C).trans hc
  have h₂ : h.major c₁ ≤ C*h.minor c₁ := hf.regular.size
  have h₃ : (h.xs c₁.1).card ≤ h.major c₁ := le_max_left ..
  obtain ⟨hl,hr⟩ := mem_product.mp hk
  refine ⟨h.xs_sub _,h.ys_sub _,?_,?_,h.separates _ _,h₂.trans (Nat.mul_le_mul_right _ h₁),?_,?_⟩
  · obtain ⟨x,hx,hx'⟩ := mem_image.mp hl
    exact ⟨x,mem_filter.mpr ⟨hx,hx'⟩⟩
  · obtain ⟨y,hy,hy'⟩ := mem_image.mp hr
    exact ⟨y,mem_filter.mpr ⟨hy,hy'⟩⟩
  · apply le_trans (le_trans hf.large (Nat.pow_le_pow_left (h₃.trans h₂) _))
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ hc
  intro x hx y hy u hu v hv
  apply (h.span (e:=(x,y)) (f:=(u,v)) (c₁:=c₁)
    (mem_product.mpr ⟨hx,hy⟩) (mem_product.mpr ⟨hu,hv⟩)).trans
  exact Nat.add_le_add_left (le_trans hf.regular.span (Nat.mul_le_mul_right _ h₁)) _

def cell (c : ℤ × ℤ) := (h.xs c.1,h.ys c.2)
def family (G : Finset (ℂ × ℂ)) : Products := (G.image h.key).image h.cell

theorem family_weight (hG : G ⊆ F) :
    ∑ z ∈ h.family G, z.1.card*z.2.card ≤ P.card^2 := by
  have hs : G.image h.key ⊆ h.grid := by
    intro c hc
    obtain ⟨e,he,rfl⟩ := mem_image.mp hc
    exact h.keys (hG he)
  unfold family
  apply (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans
  apply le_trans (sum_le_sum_of_subset hs)
  simpa only [cell,product,card_product] using h.blocks_sum

theorem family_member (he : e ∈ G) : h.cell (h.key e) ∈ h.family G :=
  mem_image_of_mem _ (mem_image_of_mem _ he)

theorem family_patch (hh : h.Refit C W G) (hm : C^2 ≤ M) :
    ∀ z ∈ h.family G, Patch P z.1 z.2 M := by
  intro z hz
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
  obtain ⟨e,he,rfl⟩ := mem_image.mp hc
  exact h.patch hm (h.keys (hh.sub he)) (hh.fit _ he)

end Geometry

end Directions.BandGap.Lift.TwoObserver.Selection
