module

public import Directions.Occupancy.DoubleFan
public import Directions.Occupancy.PairGrid

/-!
# Translates of an overlap of two direction fans

A shared direction d selects a unique vertex x d in the first fan and y d
in the second. The two circle coordinates can be rotated independently.
Any two samples determine at most twelve choices of rotations.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Grid

namespace DoubleFan

structure Matches (T A : Finset ℂ) (p q : ℂ) (x y : ℂ → ℂ) : Prop where
  unit : ∀ t ∈ A, ‖t‖ = 1
  left : ∀ d ∈ T, x d ∈ A ∧ fan p (x d) = d
  right : ∀ d ∈ T, y d ∈ A ∧ fan q (y d) = d

variable {A T : Finset ℂ} {p q : ℂ} {x y : ℂ → ℂ} {i : ℂ × ℂ} {a b : Pt}

def relation (T : Finset ℂ) (x y : ℂ → ℂ) (i : ℂ × ℂ) (a : Pt) : Prop :=
  ∃ d ∈ T, i.1 * x d = wrap a.1 ∧ i.2 * y d = wrap a.2

theorem Matches.inj₁ (h : Matches T A p q x y) : Set.InjOn x ↑T := by
  intro d hd e he hde
  exact (h.left _ hd).2.symm.trans ((congrArg (fan p) hde).trans (h.left _ he).2)

theorem Matches.inj₂ (h : Matches T A p q x y) : Set.InjOn y ↑T := by
  intro d hd e he hde
  exact (h.right _ hd).2.symm.trans ((congrArg (fan q) hde).trans (h.right _ he).2)

theorem Matches.diff (h : Matches T A p q x y) (hi : i ∈ A ×ˢ A)
    (ha : relation T x y i a) (hb : relation T x y i b) (hne : a ≠ b) :
    wrap b.1 ≠ wrap a.1 ∧ wrap b.2 ≠ wrap a.2 := by
  obtain ⟨d,hd,hx,hy⟩ := ha
  obtain ⟨e,he,hx',hy'⟩ := hb
  have hn : e ≠ d := by
    rintro rfl
    exact hne (Prod.ext (wrap_injective (hx.symm.trans hx')) (wrap_injective (hy.symm.trans hy')))
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  rw [← hx,← hx',← hy,← hy']
  exact ⟨fun hh => hn (h.inj₁ he hd (mul_left_cancel₀ (unit_ne (h.unit _ h1)) hh)),
    fun hh => hn (h.inj₂ he hd (mul_left_cancel₀ (unit_ne (h.unit _ h2)) hh))⟩

theorem Matches.fan (h : Matches T A p q x y) (hi : i ∈ A ×ˢ A)
    (ha : relation T x y i a) :
    Directions.fan p (wrap a.1/i.1) = Directions.fan q (wrap a.2/i.2) := by
  obtain ⟨d,hd,hx,hy⟩ := ha
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  rw [← hx,← hy, mul_div_cancel_left₀ _ (unit_ne (h.unit _ h1)),
    mul_div_cancel_left₀ _ (unit_ne (h.unit _ h2)), (h.left _ hd).2, (h.right _ hd).2]

theorem Matches.twelve (h : Matches T A p q x y)
    (hp : p ≠ 0) (hq : q ≠ 0) (hp' : ‖p‖ ≠ 1) (hq' : ‖q‖ ≠ 1)
    (hneq : p ≠ q) (hne : p ≠ -q)
    (a b : Pt) (hab : a ≠ b) (J : Finset (ℂ × ℂ)) (hs : J ⊆ A ×ˢ A)
    (hh : ∀ i ∈ J, relation T x y i a ∧ relation T x y i b) :
    J.card ≤ 12 := by
  by_cases hJ : J.Nonempty
  · obtain ⟨i,hi⟩ := hJ
    obtain ⟨h₁,h₂⟩ := h.diff (hs hi) (hh _ hi).1 (hh _ hi).2 hab
    have hn (z : ℝ) := unit_ne (wrap_norm z)
    refine few (x := fun j : ℂ × ℂ => wrap a.1 / j.1) (y := fun j => wrap a.2 / j.2)
      (u := wrap b.1 / wrap a.1) (v := wrap b.2 / wrap a.2)
      hp hq hp' hq' hneq hne (by rw [norm_div,wrap_norm,wrap_norm,div_one])
      (by rw [norm_div,wrap_norm,wrap_norm,div_one])
      (fun he => h₁ ((div_eq_one_iff_eq (hn _)).mp he))
      (fun he => h₂ ((div_eq_one_iff_eq (hn _)).mp he)) ?_ ?_ ?_
      (fun _ hj => h.fan (hs hj) (hh _ hj).1) ?_
    · intro j hj
      rw [norm_div, wrap_norm, h.unit _ (mem_product.mp (hs hj)).1, div_one]
    · intro j hj
      rw [norm_div, wrap_norm, h.unit _ (mem_product.mp (hs hj)).2, div_one]
    · intro j _ k _ hx hy
      simp only [div_eq_mul_inv] at hx hy
      exact Prod.ext (inv_injective (mul_left_cancel₀ (hn _) hx))
        (inv_injective (mul_left_cancel₀ (hn _) hy))
    · intro j hj
      rw [div_mul_div_cancel₀ (hn _), div_mul_div_cancel₀ (hn _)]
      exact h.fan (hs hj) (hh _ hj).2
  · simp [not_nonempty_iff_eq_empty.mp hJ]

def Mon (S : Finset ℂ) (f g : ℂ → ℝ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, f a ≤ f b → g a ≤ g b

variable {S U : Finset ℂ} {f g k : ℂ → ℝ}

theorem Mon.mono (h : Mon S f g) (hs : U ⊆ S) : Mon U f g :=
  fun _ ha _ hb => h _ (hs ha) _ (hs hb)

theorem Mon.flip (h : Mon S f g) (hi : Set.InjOn g ↑S) : Mon S g f := by
  intro a ha b hb hle
  by_contra! hn
  exact hn.ne (congrArg f (hi hb ha (le_antisymm (h _ hb _ ha hn.le) hle)))

theorem Mon.flip_neg (h : Mon S f (-g)) (hi : Set.InjOn g ↑S) : Mon S g (-f) := by
  intro a ha b hb hle
  simp only [Pi.neg_apply,neg_le_neg_iff]
  by_contra! hn
  have hh := h _ ha _ hb hn.le
  simp only [Pi.neg_apply,neg_le_neg_iff] at hh
  exact hn.ne (congrArg f (hi ha hb (le_antisymm hle hh)))

theorem linked (hf : Mon S f k ∨ Mon S f (-k)) (hg : Mon S g k ∨ Mon S g (-k))
    (hk : Set.InjOn k ↑S) :
    Ordered (S.image (fun d => (f d,g d))) := by
  have hh : Mon S f g ∨ Mon S f (-g) := by
    rcases hf with hf | hf <;> rcases hg with hg | hg
    · exact Or.inl (fun a ha b hb hl => hg.flip hk _ ha _ hb (hf a ha b hb hl))
    · exact Or.inr (fun a ha b hb hl => hg.flip_neg hk _ ha _ hb (hf a ha b hb hl))
    · right
      intro a ha b hb hl
      simp only [Pi.neg_apply,neg_le_neg_iff]
      exact hg.flip hk _ hb _ ha (neg_le_neg_iff.mp (hf a ha b hb hl))
    · left
      intro a ha b hb hl
      exact neg_le_neg_iff.mp (hg.flip_neg hk _ hb _ ha (neg_le_neg_iff.mp (hf a ha b hb hl)))
  rcases hh with hh | hh
  · left
    intro a ha b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact hh _ hu _ hv
  · right
    intro a ha b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact fun h => neg_le_neg_iff.mp (hh _ hu _ hv h)

theorem monotone_sample {R : Pt → Prop} (hr : Orderable R)
    (hf : ∀ d ∈ S, R (f d,g d)) (hi : Set.InjOn g ↑S) :
    ∃ U ⊆ S, S.card ≤ 16*U.card ∧ (Mon U f g ∨ Mon U f (-g)) := by
  classical
  let F := fun d => (f d,g d)
  have hinj : Set.InjOn F ↑S := fun _ ha _ hb he => hi ha hb (congrArg Prod.snd he)
  obtain ⟨T,ht,hn,ho⟩ := hr (S.image F) (by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    exact hf d hd)
  let U := S.filter (fun d => F d ∈ T)
  have hsub : T ⊆ U.image F := by
    intro a ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp (ht ha)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hd,ha⟩)
  have hle := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injOn hinj] at hn
  have hm (d) (hd : d ∈ U) : (f d,g d) ∈ T := (mem_filter.mp hd).2
  exact ⟨U,filter_subset ..,by omega, ho.imp
    (fun h => fun a ha b hb hl => h _ (hm a ha) _ (hm b hb) hl)
    (fun h => fun a ha b hb hl => neg_le_neg (h _ (hm a ha) _ (hm b hb) hl))⟩

theorem Matches.large_chain {h s : ℕ} (hh : 0 < h) (ha : A ⊆ roots h)
    (hm : Matches T A p q x y) (hp : ‖p‖ ≠ 1) (hq : ‖q‖ ≠ 1)
    (hc : 512*s+3 ≤ T.card) (hi : i ∈ A ×ˢ A) :
    ∃ W ⊆ (roots h).image chart ×ˢ (roots h).image chart, Ordered W ∧
      2*s ≤ W.card ∧ ∀ a ∈ W, relation T x y i a := by
  have h1 := hm.unit _ (mem_product.mp hi).1
  have h2 := hm.unit _ (mem_product.mp hi).2
  have hpt (d) (hd : d ∈ T) : x d ≠ p :=
    fun he => hp (he ▸ hm.unit _ (hm.left _ hd).1)
  have hqt (d) (hd : d ∈ T) : y d ≠ q :=
    fun he => hq (he ▸ hm.unit _ (hm.right _ hd).1)
  have hd (d) (ht : d ∈ T) : ‖d‖ = 1 := by
    rw [← (hm.left d ht).2]
    exact code_norm (sub_ne_zero.mpr (hpt _ ht))
  have hi1 : Set.InjOn (fun d => i.1*x d) ↑T :=
    fun _ ha _ hb he => hm.inj₁ ha hb (mul_left_cancel₀ (unit_ne h1) he)
  have hi2 : Set.InjOn (fun d => i.2*y d) ↑T :=
    fun _ ha _ hb he => hm.inj₂ ha hb (mul_left_cancel₀ (unit_ne h2) he)
  obtain ⟨T₁,hs1,hc1,hn1⟩ := avoid_value hi1 (-1)
  obtain ⟨T₂,hs2,hc2,hn2⟩ := avoid_value (hi2.mono (show ↑T₁ ⊆ (↑T : Set ℂ) from hs1)) (-1)
  obtain ⟨S,hS,hc3,hn⟩ := avoid_value (Function.injective_id.injOn (s := (T₂ : Set ℂ))) (-1)
  have hs := hS.trans (hs2.trans hs1)
  let f := fun d => chart (i.1*x d)
  let g := fun d => chart (i.2*y d)
  have hf (d) (h : d ∈ S) : wrap (f d) = i.1*x d :=
    wrap_chart (by rw [norm_mul,h1,hm.unit _ (hm.left _ (hs h)).1,one_mul]) (hn1 _ (hs2 (hS h)))
  have hg (d) (h : d ∈ S) : wrap (g d) = i.2*y d :=
    wrap_chart (by rw [norm_mul,h2,hm.unit _ (hm.right _ (hs h)).1,one_mul]) (hn2 _ (hS h))
  have hw (d) (h : d ∈ S) : wrap (chart d) = d := wrap_chart (hd _ (hs h)) (hn _ h)
  have hin : Set.InjOn chart ↑S :=
    fun _ ha _ hb he => (hw _ ha).symm.trans ((congrArg wrap he).trans (hw _ hb))
  have hr₁ (d) (h : d ∈ S) :
      Ratio.chartRel wrap (circleRatio i.1 1 p) (f d,chart d) := by
    have ht := circleRatio_at (unit_ne h1) one_ne_zero
      (hm.unit _ (hm.left _ (hs h)).1) (hpt _ (hs h))
    simpa only [Ratio.chartRel,hf _ h,hw _ h,one_mul,(hm.left _ (hs h)).2] using ht
  have hr₂ (d) (h : d ∈ S) :
      Ratio.chartRel wrap (circleRatio i.2 1 q) (g d,chart d) := by
    have ht := circleRatio_at (unit_ne h2) one_ne_zero
      (hm.unit _ (hm.right _ (hs h)).1) (hqt _ (hs h))
    simpa only [Ratio.chartRel,hg _ h,hw _ h,one_mul,(hm.right _ (hs h)).2] using ht
  obtain ⟨B,hB,hb,hb'⟩ := monotone_sample (Ratio.complex_orderable _) hr₁ hin
  obtain ⟨U,hU,hu,hu'⟩ := monotone_sample (Ratio.complex_orderable _)
    (fun d h => hr₂ d (hB h)) (hin.mono (show ↑B ⊆ (↑S : Set ℂ) from hB))
  have hs' := hU.trans hB
  have hinj : Set.InjOn (fun d => (f d,g d)) ↑U := by
    intro d hd e he hde
    exact hi1 (hs (hs' hd)) (hs (hs' he)) ((hf _ (hs' hd)).symm.trans
      ((congrArg wrap (congrArg Prod.fst hde)).trans (hf _ (hs' he))))
  refine ⟨_,?_,linked (hb'.imp (fun h => h.mono hU) (fun h => h.mono hU)) hu'
    (hin.mono (show ↑U ⊆ (↑S : Set ℂ) from hs')), by rw [card_image_of_injOn hinj]; omega,?_⟩
  · apply image_subset_iff.mpr
    intro d hd
    have hd' := hs (hs' hd)
    exact mem_product.mpr ⟨mem_image_of_mem _ (mul_mem_roots hh
      (ha (mem_product.mp hi).1) (ha (hm.left _ hd').1)), mem_image_of_mem _ (mul_mem_roots hh
      (ha (mem_product.mp hi).2) (ha (hm.right _ hd').1))⟩
  · intro a ha'
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha'
    exact ⟨d,hs (hs' hd),(hf _ (hs' hd)).symm,(hg _ (hs' hd)).symm⟩

theorem Matches.sparse {h : ℕ} (hh0 : 0 < h) (ha : A ⊆ roots h) (hh : h ≤ 2*A.card)
    (hm : Matches T A p q x y)
    (hp : p ≠ 0) (hq : q ≠ 0) (hp' : ‖p‖ ≠ 1) (hq' : ‖q‖ ≠ 1)
    (hneq : p ≠ q) (hne : p ≠ -q) (hn : 10^16 ≤ A.card) :
    4*T.card < A.card := by
  by_contra! hc
  let s := A.card / 4096
  have hs : 8 ≤ s := by unfold s; omega
  have hk : 512*s+3 ≤ T.card := by unfold s; omega
  choose! W hsub hord hsize hrel using (fun i hi =>
    hm.large_chain hh0 ha hp' hq' hk (i := i) hi)
  have hx : ((roots h).image chart).card ≤ 2*A.card :=
    card_image_le.trans (by rw [card_roots hh0]; omega)
  have hb : ((roots h).image chart).card ≤ 9000*s := hx.trans (by unfold s; omega)
  have hl := ordered_pair_bound (by decide : 0 < 9000) hs hb hb hsub hord hsize hrel
    (hm.twelve hp hq hp' hq' hneq hne)
  rw [card_product] at hl
  have hpos : 0 < A.card := by omega
  have hu : s ≤ 4*((9000*8)*(9000*8))*12 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hpos hpos)
    exact hl.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hx))).trans_eq
      (by ring))
  unfold s at *
  omega

end DoubleFan

end Directions
