/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoSlice

/-!
# A positive target trace absorbs an entire mixed rectangle
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

open Bands _root_.Directions.BandGap.Lift.Duo

variable {P : Flow Ω} {ω : Ω} {N R J T H q C : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}
  {x y u v : ℤ} {X Y I : Finset ℤ} {E : Finset (ℤ × ℤ)} {A : Finset ℝ}


open Observers

theorem side_absorb (hd : P.Travelling ω) (hs : P.Single ω) (he : P.Separated ω)
    (ha : ∀ i, P.speed ω i ∈ A) (q c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {N J : ℕ} {X Y : Finset ℤ} {Z U : Finset ℂ}
      {Q D : ℤ → ℂ} {G : Set ℂ}, N ≤ n → P.RayPlot ω J N Q D G →
      X ⊆ Tail.axis N → Y ⊆ Tail.axis N → X ×ˢ Y ⊆ P.exchanges ω N n →
      X.image Q ⊆ Z → Full Z U → General U → n ≤ c*(Y.image Q ∩ U).card →
      q*(X.image Q \ U).card < n := by
  obtain ⟨C,_,hc⟩ := inverse_window hd hs he ha (q*c)
  filter_upwards [hc,eventually_gt_atTop (sizeFor C),eventually_gt_atTop (C*2)]
    with n hn ht ht'
  intro N J X Y Z U Q D G hN hQ hx hy hE hz hf hg hY
  by_contra! hX
  let L := X.filter fun i => Q i ∉ U
  let R := Y.filter fun i => Q i ∈ U
  have hl : L ⊆ X := filter_subset _ _
  have hr : R ⊆ Y := filter_subset _ _
  have h₁ : X.image Q \ U ⊆ L.image Q := by
    intro a ha'
    obtain ⟨ha',hu⟩ := mem_sdiff.mp ha'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha'
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hu⟩)
  have h₂ : Y.image Q ∩ U ⊆ R.image Q := by
    intro a ha'
    obtain ⟨ha',hu⟩ := mem_inter.mp ha'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha'
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hu⟩)
  have hu : R.image Q ⊆ U := by
    intro a ha'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha'
    exact (mem_filter.mp hi).2
  have hE' : L ×ˢ R ⊆ P.exchanges ω N n := (product_subset_product hl hr).trans hE
  have hm : n^2 ≤ q*c*(L ×ˢ R).card := by
    rw [sq,card_product,mul_mul_mul_comm]
    exact Nat.mul_le_mul (hX.trans (Nat.mul_le_mul_left _ ((card_le_card h₁).trans card_image_le)))
      (hY.trans (Nat.mul_le_mul_left _ ((card_le_card h₂).trans card_image_le)))
  have gift := hn hN hQ (hl.trans hx) (hr.trans hy) (Subset.refl _) hE' hm
    (LineBound.of_general (hg.mono hu)) ht'
  obtain ⟨a,ha',hu'⟩ := gift.absorb (paired_subset (Subset.refl _)) ht hf hg hu
    ((image_mono _ hl).trans hz)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha'
  exact (mem_filter.mp hi).2 hu'

theorem swap_exchange (hs : P.Single ω) (hE : X ×ˢ Y ⊆ P.exchanges ω N T) :
    Y ×ˢ X ⊆ P.exchanges ω N T := by
  rintro ⟨y,x⟩ hp
  obtain ⟨hy,hx⟩ := mem_product.mp hp
  obtain ⟨hm,hv,ht⟩ := mem_filter.mp (hE (show (x,y) ∈ X ×ˢ Y from mem_product.mpr ⟨hx,hy⟩))
  obtain ⟨hx',hy'⟩ := mem_product.mp hm
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hy',hx'⟩,Ne.symm hv,?_⟩
  exact (hs.agree x y) ▸ (show P.contact ω x y ∈ Tail.axis T from ht)

theorem joint_absorb (hd : P.Travelling ω) (hs : P.Single ω) (he : P.Separated ω)
    (ha : ∀ i, P.speed ω i ∈ A) (q b c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {N J : ℕ} {X Y : Finset ℤ} {Z U : Finset ℂ}
      {Q D : ℤ → ℂ} {G : Set ℂ}, N ≤ n → P.RayPlot ω J N Q D G →
      X ⊆ Tail.axis N → Y ⊆ Tail.axis N → X ×ˢ Y ⊆ P.exchanges ω N n →
      (Tail.axis N).image Q ⊆ Z → Full Z U → General U → n ≤ b*X.card →
      n ≤ c*(Y.image Q ∩ U).card → q*((X ∪ Y).image Q \ U).card < n := by
  filter_upwards [side_absorb hd hs he ha (2*q+2*b) c,side_absorb hd hs he ha (2*q) (2*b)]
    with n hn hm
  intro N J X Y Z U Q D G hN hQ hx hy hE hz hf hg hX hY
  have hu := hn hN hQ hx hy hE ((image_mono _ hx).trans hz) hf hg hY
  rw [add_mul,mul_assoc 2 q,mul_assoc 2 b] at hu
  have ht : n ≤ 2*b*(X.image Q ∩ U).card := by
    have hi : (X.image Q).card = X.card :=
      card_image_of_injOn (hQ.injective.mono (by exact fun _ h => hx h))
    have hh := congrArg (b*·) ((card_sdiff_add_card_inter (X.image Q) U).trans hi)
    rw [mul_add] at hh
    rw [mul_assoc]
    omega
  have hv := hm hN hQ hy hx (swap_exchange hs hE) ((image_mono _ hy).trans hz) hf hg ht
  rw [mul_assoc 2 q] at hv
  rw [image_union,union_sdiff_distrib]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_union_le _ _))
  rw [mul_add]
  omega

end Flow

end Directions.BandGap.Lift.Rank.Wild
