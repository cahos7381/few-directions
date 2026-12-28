module

public import Directions.Occupancy.GridPack
public import Directions.Occupancy.TwoExceptions
public import Directions.Occupancy.RootFan

/-!
# A bound for the intersection of two direction fans on a root layer
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Strips

open Grid DoubleFan

variable {A T : Finset ℂ} {p q : ℂ} {x y : ℂ → ℂ} {h L : ℕ} {i : ℂ × ℂ}

def axis (h : ℕ) := (roots h).image chart

theorem charted (hh : 0 < h) (ha : A ⊆ roots h)
    (hl : ∀ d ∈ T, x d ∈ A ∧ fan p (x d) = d)
    (hp : ‖p‖ ≠ 1) {u : ℂ} (hu : u ∈ roots h)
    (hn : ∀ d ∈ T, u*x d ≠ -1) (ht : ∀ d ∈ T, d ≠ -1) :
    let f := fun d => chart (u*x d)
    (∀ d ∈ T, f d ∈ axis h) ∧ Set.InjOn f ↑T ∧
      (∀ d ∈ T, u*x d = wrap (f d)) ∧ Curve T f chart := by
  intro f
  have hx (d) (hd : d ∈ T) := ha (hl d hd).1
  have he (d) (hd : d ∈ T) : x d ≠ p := fun e => hp (e ▸ roots_unit hh (hx d hd))
  have hs (d) (hd : d ∈ T) : wrap (f d) = u*x d :=
    wrap_chart (roots_unit hh (mul_mem_roots hh hu (hx d hd))) (hn d hd)
  refine ⟨fun d hd => mem_image_of_mem _ (mul_mem_roots hh hu (hx d hd)),?_,
    fun d hd => (hs d hd).symm,circle (f := circleRatio u 1 p) ?_⟩
  · intro d hd e hf hc
    have he' : x d = x e := mul_left_cancel₀ (unit_ne (roots_unit hh hu))
      ((hs d hd).symm.trans ((congrArg wrap hc).trans (hs e hf)))
    exact (hl d hd).2.symm.trans ((congrArg (fan p) he').trans (hl e hf).2)
  intro d hd
  have hw : wrap (chart d) = d := wrap_chart (by
    rw [←(hl d hd).2]
    exact code_norm (sub_ne_zero.mpr (he d hd))) (ht _ hd)
  have ht' := circleRatio_at (unit_ne (roots_unit hh hu)) one_ne_zero
    (roots_unit hh (hx d hd)) (he d hd)
  simpa only [Ratio.chartRel,hs d hd,hw,one_mul,(hl d hd).2] using ht'

theorem pair_cells (hh : 0 < h) (hl : 0 < L)
    (hm : DoubleFan.Matches T (roots h) p q x y) (hp : ‖p‖ ≠ 1) (hq : ‖q‖ ≠ 1)
    (hc : 5 ≤ T.card) (hi : i ∈ roots h ×ˢ roots h) :
    ∃ W ⊆ axis h ×ˢ axis h, (W.image (box (axis h) (axis h) L L)).card ≤ 8*(h/L+1) ∧
      T.card ≤ W.card+3 ∧ ∀ a ∈ W, relation T x y i a := by
  obtain ⟨hu,hv⟩ := mem_product.mp hi
  have hi1 : Set.InjOn (fun d => i.1*x d) ↑T :=
    fun _ ha _ hb he => hm.inj₁ ha hb (mul_left_cancel₀ (unit_ne (hm.unit _ hu)) he)
  have hi2 : Set.InjOn (fun d => i.2*y d) ↑T :=
    fun _ ha _ hb he => hm.inj₂ ha hb (mul_left_cancel₀ (unit_ne (hm.unit _ hv)) he)
  obtain ⟨T₁,hs1,hc1,hn1⟩ := avoid_value hi1 (-1)
  obtain ⟨T₂,hs2,hc2,hn2⟩ := avoid_value (hi2.mono (coe_subset.mpr hs1)) (-1)
  obtain ⟨S,hS,hc3,hn⟩ := avoid_value (Function.injective_id.injOn (s := (T₂ : Set ℂ))) (-1)
  have hs := hS.trans (hs2.trans hs1)
  obtain ⟨hf,hf',hf'',hcf⟩ := charted (x := x) hh (Subset.refl _)
    (fun d hd => hm.left d (hs hd)) hp hu (fun _ hd => hn1 _ (hs2 (hS hd))) hn
  obtain ⟨hg,_,hg'',hcg⟩ := charted (x := y) hh (Subset.refl _)
    (fun d hd => hm.right d (hs hd)) hq hv (fun _ hd => hn2 _ (hS hd)) hn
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
  have hb := bridge hf hg hl hl hcf hcg hn'
  have ht : (axis h).card ≤ h := card_image_le.trans_eq (card_roots hh)
  have ht' : (axis h).card/L ≤ h/L := Nat.div_le_div_right ht
  refine ⟨_,image_subset_iff.mpr (fun t h => mem_product.mpr ⟨hf _ h,hg _ h⟩),
    hb.trans (by omega),?_,?_⟩
  · rw [card_image_of_injOn (fun _ ha _ hb he => hf' ha hb (congrArg Prod.fst he))]
    omega
  intro a ha
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
  exact ⟨d,hs hd,hf'' _ hd,hg'' _ hd⟩

theorem overlap (hh : 0 < h) (hl : 0 < L) (ha : A ⊆ roots h)
    (hm : DoubleFan.Matches T A p q x y) (hp : p ≠ 0) (hq : q ≠ 0)
    (hp' : ‖p‖ ≠ 1) (hq' : ‖q‖ ≠ 1) (hne : p ≠ q) (hne' : p ≠ -q) :
    T.card ≤ 8*(h/L+1) + 3 + L*L*6 := by
  by_cases hc : 5 ≤ T.card
  case neg => have : 0 ≤ h/L := Nat.zero_le _; omega
  have he : DoubleFan.Matches T (roots h) p q x y := ⟨fun _ h => roots_unit hh h,
    fun d h => ⟨ha (hm.left d h).1,(hm.left d h).2⟩,
    fun d h => ⟨ha (hm.right d h).1,(hm.right d h).2⟩⟩
  choose! W hW hb hn hr using (fun i hi => pair_cells hh hl he hp' hq' hc (i := i) hi)
  let s := T.card-(8*(h/L+1)+3)
  have ht : ∀ i ∈ roots h ×ˢ roots h, ((W i).image (box (axis h) (axis h) L L)).card+s ≤
      (W i).card := by
    intro i hi
    have := card_image_le (f := box (axis h) (axis h) L L) (s := W i)
    have := hn i hi
    have := hb i hi
    unfold s
    omega
  have hs := pack hl hl hW ht hr (he.twelve hp hq hp' hq' hne hne')
  rw [card_product] at hs
  have ht := card_image_le (f := chart) (s := roots h)
  have hu : s*2 ≤ L*L*12 := by
    rw [mul_assoc ((roots h).card*(roots h).card) s 2] at hs
    have hpos : 0 < (roots h).card := by rwa [card_roots hh]
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hpos hpos)
    refine hs.trans ?_
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul ht ht))).trans_eq
      (by ring)
  unfold s at hu
  omega

end Strips

end Directions
