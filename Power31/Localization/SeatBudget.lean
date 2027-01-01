/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatBins

/-!
# Disjoint intervals and their total weighted cost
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

theorem disjoint_cost {A : Finset α} {U : Finset ℕ} (f : α → Finset ℕ)
    (hs : ∀ a ∈ A, f a ⊆ U)
    (hd : ∀ a ∈ A, ∀ b ∈ A, ∀ j, j ∈ f a → j ∈ f b → a=b) :
    ∑ a ∈ A, (f a).card ≤ U.card := by
  have hh : (A : Set α).PairwiseDisjoint f := by
    intro a ha b hb hn
    exact disjoint_left.mpr fun {j} hu hv => hn (hd _ ha _ hb j hu hv)
  rw [←card_biUnion hh]
  apply card_le_card
  exact biUnion_subset_iff_forall_subset.mpr hs

theorem sum_keys [DecidableEq β] {A : Finset α} {U : Finset β} (f : α → β)
    (hf : ∀ a ∈ A, f a ∈ U) :
    ∑ b ∈ U, (A.filter fun a => f a=b).card = A.card := by
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem hf]

namespace Geometry

variable (h : Geometry P F K) {a₁ b₁ a₂ b₂ : ℤ} {c₁ c₂ : ℤ × ℤ}

theorem left_colors (ha : a₁ ∈ h.leftKeys) (hb : a₂ ∈ h.leftKeys) : a₁%8 = a₂%8 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact h.colors.heights _ hx _ hy

theorem right_colors (ha : b₁ ∈ h.rightKeys) (hb : b₂ ∈ h.rightKeys) : b₁%8 = b₂%8 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact h.colors.lengths _ hx _ hy

theorem share_left (hb : b₁ ∈ h.rightKeys) (hb' : b₂ ∈ h.rightKeys)
    (h₁ : j ∈ h.labels (a₁,b₁)) (h₂ : j ∈ h.labels (a₁,b₂)) : b₁=b₂ := by
  have hc := h.right_colors hb hb'
  obtain ⟨hl,hr⟩ := h.label_units h₁
  obtain ⟨hl',hr'⟩ := h.label_units h₂
  have hs : 0 ≤ swing P h.cut j := abs_nonneg _
  dsimp only at hl hr hl' hr'
  rcases lt_trichotomy b₁ b₂ with hh|hh|hh
  · have hu := mul_le_mul_of_nonneg_left (unit_gap hc hh) hs
    linarith only [hu,hl,hr',unit_pos a₁]
  · exact hh
  have hu := mul_le_mul_of_nonneg_left (unit_gap hc.symm hh) hs
  linarith only [hu,hl',hr,unit_pos a₁]

theorem share_right (ha : a₁ ∈ h.leftKeys) (ha' : a₂ ∈ h.leftKeys)
    (h₁ : j ∈ h.labels (a₁,b₁)) (h₂ : j ∈ h.labels (a₂,b₁)) : a₁=a₂ := by
  have hc := h.left_colors ha ha'
  obtain ⟨hl,hr⟩ := h.label_units h₁
  obtain ⟨hl',hr'⟩ := h.label_units h₂
  dsimp only at hl hr hl' hr'
  rcases lt_trichotomy a₁ a₂ with hh|hh|hh
  · linarith only [unit_gap hc hh,hr,hl',unit_pos a₁]
  · exact hh
  linarith only [unit_gap hc.symm hh,hr',hl,unit_pos a₂]

theorem xs_sum : ∑ a ∈ h.leftKeys, (h.xs a).card ≤ P.card := by
  unfold xs leftKeys
  rw [sum_keys h.xi (fun _ hx => mem_image_of_mem _ hx)]
  exact card_le_card h.narrow.inputs

theorem ys_sum : ∑ b ∈ h.rightKeys, (h.ys b).card ≤ P.card := by
  unfold ys rightKeys
  rw [sum_keys h.yi (fun _ hy => mem_image_of_mem _ hy)]
  exact card_le_card h.narrow.outputs

theorem blocks_sum : ∑ c ∈ h.grid, (h.product c).card ≤ P.card^2 := by
  unfold grid product
  simp_rw [sum_product,card_product,←mul_sum,←sum_mul,sq]
  exact Nat.mul_le_mul h.xs_sum h.ys_sum

theorem left_budget (a : ℤ) :
    ∑ b ∈ h.rightKeys, (h.labels (a,b)).card ≤ (slopeSet P).card := by
  calc
    _ ≤ (Finset.range (slopeSet P).card).card := by
      apply disjoint_cost _ (fun _ _ => filter_subset _ _)
      exact fun _ hb _ hb' _ h₁ h₂ => h.share_left hb hb' h₁ h₂
    _ = _ := card_range _

theorem right_budget (b : ℤ) :
    ∑ a ∈ h.leftKeys, (h.labels (a,b)).card ≤ (slopeSet P).card := by
  calc
    _ ≤ (Finset.range (slopeSet P).card).card := by
      apply disjoint_cost _ (fun _ _ => filter_subset _ _)
      exact fun _ ha _ ha' _ h₁ h₂ => h.share_right ha ha' h₁ h₂
    _ = _ := card_range _

def cost (c : ℤ × ℤ) := (h.labels c).card*((h.xs c.1).card+(h.ys c.2).card)

theorem cost_bound (hD : (lines P).card ≤ D*P.card) :
    ∑ c ∈ h.grid, h.cost c ≤ 2*D*P.card^2 := by
  rw [card_lines] at hD
  have ht : (slopeSet P).card ≤ D*P.card := card_image_le.trans hD
  unfold cost grid
  simp_rw [mul_add,sum_add_distrib]
  rw [sum_product,sum_product_right,show 2*D*P.card^2 = D*P.card*P.card+D*P.card*P.card by ring]
  apply Nat.add_le_add
  · simp_rw [←sum_mul]
    calc
      _ ≤ ∑ a ∈ h.leftKeys, D*P.card*(h.xs a).card := sum_le_sum fun a _ =>
        Nat.mul_le_mul_right _ ((h.left_budget a).trans ht)
      _ ≤ _ := by rw [←mul_sum];exact Nat.mul_le_mul_left _ h.xs_sum
  simp_rw [←sum_mul]
  calc
    _ ≤ ∑ b ∈ h.rightKeys, D*P.card*(h.ys b).card := sum_le_sum fun b _ =>
      Nat.mul_le_mul_right _ ((h.right_budget b).trans ht)
    _ ≤ _ := by rw [←mul_sum];exact Nat.mul_le_mul_left _ h.ys_sum

end Geometry

end Directions.BandGap.Lift.TwoObserver.Selection
