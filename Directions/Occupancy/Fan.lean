module

public import Directions.Occupancy.CircleGraph

/-!
# Direction fans from points off the circle

The graph associated with (u,v,p) consists of
    (u t, v · code (t - p))
for t on the unit circle. General position makes the second coordinate
injective, so that the two chart exceptions cost at most two samples.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

theorem avoid_value {α β : Type*} {D : Finset α} {f : α → β} (hi : Set.InjOn f ↑D) (y : β) :
    ∃ T ⊆ D, D.card ≤ T.card + 1 ∧ ∀ t ∈ T, f t ≠ y := by
  classical
  have hl : (D.filter fun t => f t = y).card ≤ 1 := by
    by_contra! h
    obtain ⟨x, hx, x', hx', hn⟩ := one_lt_card.mp h
    obtain ⟨h1, he⟩ := mem_filter.mp hx
    obtain ⟨h2, he'⟩ := mem_filter.mp hx'
    exact hn (hi h1 h2 (he.trans he'.symm))
  have := card_filter_add_card_filter_not (s := D) (fun t => f t = y)
  exact ⟨_, filter_subset (fun t => ¬f t = y) D, by omega, fun _ hx => (mem_filter.mp hx).2⟩

theorem overlap {α β : Type*} [DecidableEq β] {D : Finset α} {U E : Finset β} {f : α → β}
    (hi : Set.InjOn f ↑D) (hD : ∀ x ∈ D, f x ∈ U) (hE : E ⊆ U) :
    ∃ T ⊆ D, D.card + E.card ≤ U.card + T.card ∧ ∀ t ∈ T, f t ∈ E := by
  let T := D.filter fun t => f t ∈ E
  have hs : D.image f ∩ E ⊆ T.image f := by
    intro y hy
    obtain ⟨hm, he⟩ := mem_inter.mp hy
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
    exact mem_image_of_mem f (mem_filter.mpr ⟨ht, he⟩)
  have hd := (card_le_card hs).trans card_image_le
  have hu := card_le_card (union_subset (image_subset_iff.mpr hD) hE)
  have hc := card_union_add_card_inter (D.image f) E
  rw [card_image_of_injOn hi] at hc
  exact ⟨T, filter_subset _ _, by omega, fun _ hx => (mem_filter.mp hx).2⟩

def fan (p t : ℂ) : ℂ := code (t - p)

variable {P A T X Y : Finset ℂ} {p u v t : ℂ}

theorem General.fan_injective (hg : General P) (hp : p ∈ P)
    (hs : T ⊆ P) (hn : p ∉ T) : Set.InjOn (fan p) ↑T := by
  intro x hx y hy he
  have hpx : p ≠ x := fun e => hn (e.symm ▸ hx)
  have hpy : p ≠ y := fun e => hn (e.symm ▸ hy)
  by_contra hne
  exact hg _ hp _ (hs hx) _ (hs hy) hpx hpy hne ((collinear_iff_code hpx hpy).mpr he)

theorem General.fan_overlap (hg : General P) (hp : p ∈ P)
    (hs : A ⊆ P) (hn : p ∉ A) :
    ∃ T ⊆ A, A.card + (codes A).card ≤ (codes P).card + T.card ∧
      ∀ t ∈ T, fan p t ∈ codes A :=
  overlap (hg.fan_injective hp hs hn)
    (fun _ hx => code_sub_mem (hs hx) hp (fun he => hn (he ▸ hx))) (codes_mono hs)

open Grid

def circleRatio (u v p : ℂ) : Ratio ℂ := ⟨u * p, u ^ 2 / v, u * conj p / v⟩

theorem circleRatio_good (hu : u ≠ 0) (hv : v ≠ 0) (hp : ‖p‖ ≠ 1) :
    (circleRatio u v p).Good := by
  intro he
  change u ^ 2 / v = u * p * (u * conj p / v) at he
  have h1 : p * conj p = 1 := by
    field_simp at he
    exact he.symm
  rw [Complex.mul_conj'] at h1
  have h2 : ‖p‖ ^ 2 = 1 := by exact_mod_cast h1
  exact hp (by nlinarith [norm_nonneg p])

theorem circleRatio_at (hu : u ≠ 0) (hv : v ≠ 0) (ht : ‖t‖ = 1) (hne : t ≠ p) :
    (circleRatio u v p).At (u * t) (v * fan p t) := by
  have htc := unit_conj ht
  have hn : conj (t - p) ≠ 0 := by simpa only [map_ne_zero] using sub_ne_zero.mpr hne
  have hd : u ^ 2 / v - u * conj p / v * (u * t) =
      u ^ 2 / v * t * conj (t - p) := by
    rw [map_sub]
    linear_combination -(u ^ 2 / v) * htc
  refine ⟨mul_ne_zero hu (unit_ne ht), ?_, ?_⟩
  · change u ^ 2 / v - u * conj p / v * (u * t) ≠ 0
    rw [hd]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero _ hu) hv) (unit_ne ht)) hn
  · change v * ((t - p) / conj (t - p)) * (u ^ 2 / v - u * conj p / v * (u * t)) =
      u * t * (u * t - u * p)
    rw [hd]
    field_simp

theorem circleRatio_hits {n : ℕ} (hn : n + 2 ≤ T.card)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ht : ∀ t ∈ T, ‖t‖ = 1)
    (hp : p ∉ T) (hi : Set.InjOn (fan p) ↑T)
    (hx : ∀ t ∈ T, u * t ∈ X) (hy : ∀ t ∈ T, v * fan p t ∈ Y) :
    Hits (Ratio.chartRel wrap (circleRatio u v p)) (X.image chart) (Y.image chart) n := by
  have hux := (mul_right_injective₀ (unit_ne hu)).injOn (s := (T : Set ℂ))
  obtain ⟨S, hs, hsc, hsn⟩ := avoid_value hux (-1)
  have hvy : Set.InjOn (fun t => v * fan p t) ↑S :=
    fun _ ha _ hb he => hi (hs ha) (hs hb) (mul_left_cancel₀ (unit_ne hv) he)
  obtain ⟨D, hd, hdc, hdn⟩ := avoid_value hvy (-1)
  have hsub := hd.trans hs
  have hx' : ∀ t ∈ D, wrap (chart (u * t)) = u * t :=
    fun t hm => wrap_chart (by rw [norm_mul, hu, ht _ (hsub hm), one_mul]) (hsn _ (hd hm))
  have hne : ∀ t ∈ D, t ≠ p := fun _ hm he => hp (he ▸ hsub hm)
  have hy' : ∀ t ∈ D, wrap (chart (v * fan p t)) = v * fan p t := by
    intro t hm
    exact wrap_chart (by rw [norm_mul, hv, fan, code_norm (sub_ne_zero.mpr (hne _ hm)), one_mul])
      (hdn _ hm)
  apply hits_of_injection (D := D) (f := fun t => (chart (u * t), chart (v * fan p t))) (by omega)
  · exact fun _ hm => mem_product.mpr ⟨mem_image_of_mem _ (hx _ (hsub hm)),
      mem_image_of_mem _ (hy _ (hsub hm))⟩
  · intro t hm
    simp only [Ratio.chartRel, hx' _ hm, hy' _ hm]
    exact circleRatio_at (unit_ne hu) (unit_ne hv) (ht _ (hsub hm)) (hne _ hm)
  · intro t hm s hm' he
    have he' : chart (u * t) = chart (u * s) := congrArg Prod.fst he
    apply mul_left_cancel₀ (unit_ne hu)
    rw [← hx' _ hm, ← hx' _ hm', he']

end Directions
