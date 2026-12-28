module

public import Directions.Classification.Escape28Observers

/-!
# A small position code forces angular crowding on almost every long edge
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28

variable {P S D : Finset ℂ} {x y z u v w p : ℂ} {B q r δ : ℝ} {a Q : ℕ}

def edgeCode (e : ℂ × ℂ) := code (e.1-e.2)

def rare (P S : Finset ℂ) (q δ : ℝ) (Q : ℕ) :=
  ((long S q).image edgeCode).filter fun d =>
    Q^5*(node (codes P) δ d).card < P.card

def richCodes (P : Finset ℂ) (δ : ℝ) (Q : ℕ) :=
  (codes P).filter fun d => P.card ≤ Q^5*(node (codes P) δ d).card

theorem codes_near (h₁ : (x,y) ∈ long S q) (h₂ : (u,v) ∈ long S q)
    (hδ : 0 < δ) (hx : ‖u-x‖ ≤ δ*q/4) (hy : ‖v-y‖ ≤ δ*q/4) :
    dist (edgeCode (x,y)) (edgeCode (u,v)) ≤ δ := by
  obtain ⟨⟨_,_,hn⟩,_⟩ := mem_long.mp h₁
  obtain ⟨⟨_,_,hn'⟩,hv⟩ := mem_long.mp h₂
  have hm : 2*‖u-v-(x-y)‖ ≤ δ*‖u-v-0‖ := by
    rw [show u-v-(x-y) = (u-x)-(v-y) by ring,sub_zero]
    change q < ‖u-v‖ at hv
    linarith [norm_sub_le (u-x) (v-y),mul_lt_mul_of_pos_left hv hδ]
  simpa only [edgeCode,sub_zero] using
    label_of_short_move (sub_ne_zero.mpr hn) (sub_ne_zero.mpr hn') hm

theorem code_size {F : ℂ → ℂ × ℂ}
    (hf : (S.image F).card ≤ (2*Q)^2)
    (hd : ∀ p ∈ S, ∀ z ∈ S, F p = F z → ‖z-p‖ ≤ δ*q/4)
    (hδ : 0 < δ) (hD : D ⊆ (long S q).image edgeCode) (hs : BandGap.Apart D (δ/2)) :
    D.card ≤ (2*Q)^4 := by
  choose! e he using fun d h => mem_image.mp (hD (show d ∈ D from h))
  let key := fun d => (F (e d).1,F (e d).2)
  have hi : Set.InjOn key ↑D := by
    intro d hd' b hb hh
    by_contra hn
    obtain ⟨hx,hy,_⟩ := (mem_long.mp (he d hd').1).1
    obtain ⟨hu,hv,_⟩ := (mem_long.mp (he b hb).1).1
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh
    have hc := codes_near (he d hd').1 (he b hb).1 hδ
      (hd _ hx _ hu h₁) (hd _ hy _ hv h₂)
    rw [(he d hd').2,(he b hb).2] at hc
    exact (show 2*(δ/2) < dist d b from hs hd' hb hn).not_ge (by linarith)
  have hu : D.image key ⊆ S.image F ×ˢ S.image F := by
    apply image_subset_iff.mpr
    intro d hd'
    obtain ⟨hx,hy,_⟩ := (mem_long.mp (he d hd').1).1
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
  rw [← card_image_of_injOn hi]
  exact (card_le_card hu).trans (by rw [card_product]; exact (Nat.mul_le_mul hf hf).trans_eq (by ring))

theorem rare_count {F : ℂ → ℂ × ℂ} (hS : S ⊆ P) (hQ : 0 < Q)
    (hf : (S.image F).card ≤ (2*Q)^2)
    (hd : ∀ p ∈ S, ∀ z ∈ S, F p = F z → ‖z-p‖ ≤ δ*q/4)
    (hδ : 0 < δ) : Q*(rare P S q δ Q).card ≤ 16*P.card := by
  let R := rare P S q δ Q
  obtain ⟨D,hD,hs,hcov⟩ := net R (by positivity : 0 ≤ δ/2)
  have hn := code_size hf hd hδ (hD.trans (filter_subset _ _)) hs
  have hsub : R ⊆ D.biUnion (node (codes P) δ) := by
    intro d hd'
    obtain ⟨b,hb,hdb⟩ := hcov d hd'
    refine mem_biUnion.mpr ⟨b,hb,mem_node.mpr ⟨?_,by linarith⟩⟩
    obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_filter.mp hd').1
    obtain ⟨hx,hy,hne⟩ := (mem_long.mp he).1
    exact code_sub_mem (hS hx) (hS hy) hne
  have hh : Q^5*R.card ≤ D.card*P.card := by
    refine (Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)).trans ?_
    rw [mul_sum,← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun d hd' => (mem_filter.mp (hD hd')).2.le
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < Q^4)
  linarith only [hh,Nat.mul_le_mul_right P.card hn]

end Directions.BandGap.Escape28
