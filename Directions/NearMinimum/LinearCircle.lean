module

public import Directions.NearMinimum.LinearPairs

/-!
# Two observers of an arbitrary subset of the unit circle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

open Grid Strips DoubleFan

variable {A T : Finset ℂ} {p q : ℂ} {x y : ℂ → ℂ} {L D : ℕ} {i : ℂ × ℂ}

def circle_axis (A : Finset ℂ) := ((codes A).image (-·)).image chart

theorem circle_chart (ha : ∀ t ∈ A, ‖t‖ = 1)
    (hl : ∀ d ∈ T, x d ∈ A ∧ fan p (x d) = d)
    (hp : ‖p‖ ≠ 1) {u : ℂ} (hu : u ∈ A) (hne : ∀ d ∈ T, x d ≠ u)
    (hn : ∀ d ∈ T, u*x d ≠ -1) (ht : ∀ d ∈ T, d ≠ -1) :
    let f := fun d => chart (u*x d)
    (∀ d ∈ T, f d ∈ circle_axis A) ∧ Set.InjOn f ↑T ∧
      (∀ d ∈ T, u*x d = wrap (f d)) ∧ Curve T f chart := by
  intro f
  have hx (d) (hd : d ∈ T) := ha _ (hl d hd).1
  have he (d) (hd : d ∈ T) : x d ≠ p := fun e => hp (e ▸ hx d hd)
  have hs (d) (hd : d ∈ T) : wrap (f d) = u*x d :=
    wrap_chart (by rw [norm_mul,ha _ hu,hx d hd,one_mul]) (hn d hd)
  refine ⟨?_,?_,
    fun d hd => (hs d hd).symm,circle (f := circleRatio u 1 p) ?_⟩
  · intro d hd
    apply mem_image_of_mem
    refine mem_image.mpr ⟨_,code_sub_mem hu (hl _ hd).1 (hne _ hd).symm,?_⟩
    rw [code_chord (ha _ hu) (hx d hd) (hne _ hd).symm,neg_neg]
  · intro d hd e hf hc
    have he' : x d = x e := mul_left_cancel₀ (unit_ne (ha _ hu))
      ((hs d hd).symm.trans ((congrArg wrap hc).trans (hs e hf)))
    exact (hl d hd).2.symm.trans ((congrArg (fan p) he').trans (hl e hf).2)
  intro d hd
  have hw : wrap (chart d) = d := wrap_chart (by
    rw [←(hl d hd).2]
    exact code_norm (sub_ne_zero.mpr (he d hd))) (ht _ hd)
  have ht' := circleRatio_at (unit_ne (ha _ hu)) one_ne_zero
    (hx d hd) (he d hd)
  simpa only [Ratio.chartRel,hs d hd,hw,one_mul,(hl d hd).2] using ht'

theorem circle_cells (hl : 0 < L) (hm : DoubleFan.Matches T A p q x y)
    (hp : ‖p‖ ≠ 1) (hq : ‖q‖ ≠ 1) (hc : 7 ≤ T.card) (hi : i ∈ A ×ˢ A) :
    Cells T.card (circle_axis A) L (relation T x y) i := by
  obtain ⟨hu,hv⟩ := mem_product.mp hi
  have hi1 : Set.InjOn (fun d => i.1*x d) ↑T :=
    fun _ ha _ hb he => hm.inj₁ ha hb (mul_left_cancel₀ (unit_ne (hm.unit _ hu)) he)
  have hi2 : Set.InjOn (fun d => i.2*y d) ↑T :=
    fun _ ha _ hb he => hm.inj₂ ha hb (mul_left_cancel₀ (unit_ne (hm.unit _ hv)) he)
  obtain ⟨T₁,hs1,hc1,hn1⟩ := avoid_value hi1 (-1)
  obtain ⟨T₂,hs2,hc2,hn2⟩ := avoid_value (hi2.mono (coe_subset.mpr hs1)) (-1)
  obtain ⟨T₃,hs3,hc3,hn3⟩ := avoid_value (hm.inj₁.mono (coe_subset.mpr (hs2.trans hs1))) i.1
  obtain ⟨T₄,hs4,hc4,hn4⟩ := avoid_value
    (hm.inj₂.mono (coe_subset.mpr (hs3.trans (hs2.trans hs1)))) i.2
  obtain ⟨S,hS,hc5,hn⟩ := avoid_value (Function.injective_id.injOn (s := (T₄ : Set ℂ))) (-1)
  have hs' := hS.trans (hs4.trans hs3)
  have hs := hs'.trans (hs2.trans hs1)
  obtain ⟨hf,hf',hf'',hcf⟩ := circle_chart (x := x) hm.unit
    (fun d hd => hm.left d (hs hd)) hp hu (fun _ hd => hn3 _ (hs4 (hS hd)))
      (fun _ hd => hn1 _ (hs2 (hs' hd))) hn
  obtain ⟨hg,_,hg'',hcg⟩ := circle_chart (x := y) hm.unit
    (fun d hd => hm.right d (hs hd)) hq hv (fun _ hd => hn4 _ (hS hd))
      (fun _ hd => hn2 _ (hs' hd)) hn
  have hn' (w : ℝ) : ∃ i ∈ S, chart i ≠ w := by
    by_contra! h'
    have ht : S ⊆ {wrap w} := by
      intro d hd
      rw [mem_singleton,←h' d hd]
      exact (wrap_chart (by
        rw [←(hm.left _ (hs hd)).2]
        exact code_norm (sub_ne_zero.mpr
          (fun he => hp (he ▸ hm.unit _ (hm.left _ (hs hd)).1)))) (hn _ hd)).symm
    have := card_le_card ht
    rw [card_singleton] at this
    omega
  exact cells_of_bridge hl (by omega) hf hg hf' hcf hcg hn'
    (fun _ hd => ⟨_,hs hd,hf'' _ hd,hg'' _ hd⟩)

theorem shared_circle (h : Size D A.card (codes A).card)
    (hu : ∀ t ∈ A, ‖t‖ = 1) (hp : p ≠ 0) (hq : q ≠ 0)
    (hp' : ‖p‖ ≠ 1) (hq' : ‖q‖ ≠ 1) (hne : p ≠ q) (hne' : p ≠ -q) :
    8*D^2*(shared A p q).card ≤ (codes A).card := by
  obtain ⟨x,y,hx,hy⟩ := share A p q
  have hm : DoubleFan.Matches (shared A p q) A p q x y := ⟨hu,hx,hy⟩
  exact h.pairs (U := circle_axis A) (card_image_le.trans card_image_le)
    (fun hc _ hl _ hi => circle_cells hl hm hp' hq' hc hi)
    (hm.twelve hp hq hp' hq' hne hne')

end LinearBound

end Directions
