module

public import Directions.Occupancy.FourGeometry
public import Directions.Occupancy.RootIncidence
public import Directions.Occupancy.ApexCount

/-!
# A single unit of slack in the tangent bound

At opposite poles, the axis is an additional direction unless it already
occurs on the polygon. We keep track of that direction, the tangencies
and the holes paid for by actual secants.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open Finset

variable {P A B T : Finset ℂ} {p x y z t u : ℂ} {h : ℕ}

theorem Through.swap (hy : Through p x y) : Through p y x := by
  unfold Through at *
  rw [mul_comm y,add_comm y]
  exact hy

theorem Through.fan_eq (hy : Through p x y) (hx : ‖x‖ = 1) (hp : ‖p‖ ≠ 1) :
    fan p x = -(x*y) := by
  have hn : x ≠ p := fun e => hp (e ▸ hx)
  rw [fan,code,div_eq_iff (show conj (x-p) ≠ 0 by
    simpa only [map_ne_zero] using sub_ne_zero.mpr hn),map_sub]
  unfold Through at hy
  linear_combination -hy + y*unit_conj hx

theorem Through.forbidden (hy : Through p x y) (hg : General P) (hm : p ∈ P)
    (hpx : x ∈ P) (hpy : y ∈ P) (hx : ‖x‖ = 1) (hy' : ‖y‖ = 1)
    (hp : ‖p‖ ≠ 1) (hn : x ≠ y) : False := by
  have h₁ : p ≠ x := fun e => hp (e.symm ▸ hx)
  have h₂ : p ≠ y := fun e => hp (e.symm ▸ hy')
  apply hg _ hm _ hpx _ hpy h₁ h₂ hn
  rw [collinear_iff_code h₁ h₂]
  change fan p x = fan p y
  rw [hy.fan_eq hx hp,hy.swap.fan_eq hy' hp,mul_comm]

theorem pole_code (hp : p ≠ 0) : code (-p-p) = code p := by
  rw [code,code,map_sub,map_neg,div_eq_div_iff
    (by rw [←map_neg,←map_sub]; simpa only [map_ne_zero] using (sub_ne_zero.mpr (show -p ≠ p from fun e => hp (neg_eq_self.mp e))))
    (by simpa using hp)]
  ring

theorem axis_distinct (hg : General P) (hm : p ∈ P) (hn : -p ∈ P) (hp : p ≠ 0)
    (hx : x ∈ P) (hu : ‖x‖ = 1) (ho : ‖p‖ ≠ 1) : fan p x ≠ code p := by
  intro he
  have h₁ : p ≠ -p := fun e => hp (neg_eq_self.mp e.symm)
  have h₂ : p ≠ x := fun e => ho (e.symm ▸ hu)
  have h₃ : -p ≠ x := fun e => ho (by rw [← norm_neg,e,hu])
  exact hg _ hm _ hn _ hx h₁ h₂ h₃ ((collinear_iff_code h₁ h₂).mpr
    ((pole_code hp).trans he.symm))

/-- Split the old directions into contacts and charged holes. -/
theorem charged (hg : General P) (hs : A ⊆ P) (hm : p ∈ P)
    (ho : ‖p‖ ≠ 1) (hh : 0 < h) (ha : OneLayer A h)
    (ht : T ⊆ A) (hd : ∀ t ∈ T, fan p t ∈ codes A) :
    ∃ U ⊆ A, ∃ B ⊆ roots h \ A,
      (∀ x ∈ U, Touch p x) ∧ (∀ x ∈ B, ∃ y ∈ A, Through p x y) ∧
      U.card ≤ 2 ∧ U.card + B.card = T.card := by
  rw [ha.dirs] at hd
  have hu (t : ℂ) (ht : t ∈ A) := roots_unit hh (ha.sub ht)
  have hpa : p ∉ A := fun h => ho (hu p h)
  let D := T.filter fun t => ¬partner p t = t
  have hb : D ⊆ T := filter_subset ..
  have hi := injective ho hh (ht.trans ha.sub) hd
  have hx : D.image (partner p) ⊆ roots h \ A := by
    intro x hx
    obtain ⟨t, h, rfl⟩ := mem_image.mp hx
    exact mem_sdiff.mpr ⟨partner_mem hh (ha.sub (ht (hb h))) (hd _ (hb h)),
      partner_missing hg hs hm hpa hu (ht (hb h)) (mem_filter.mp h).2⟩
  refine ⟨_, (filter_subset (fun t => partner p t = t) T).trans ht,
    _, hx, ?_, ?_, tangent_bound ho (fun x hx => hu x (ht hx)), ?_⟩
  · intro v hv
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    have h := incidence (hu _ (ht hv)) (show v ≠ p from fun e => hpa (e ▸ ht hv))
    rw [hv'] at h
    exact h
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have hym := ht (hb hy)
    refine ⟨y,hym,?_⟩
    rw [Through,incidence (hu _ hym) (show y ≠ p from fun e => hpa (e ▸ hym)),add_comm]
  rw [card_image_of_injOn (hi.mono (show (D : Set ℂ) ⊆ T from hb))]
  exact card_filter_add_card_filter_not _

theorem Touch.code_eq (ht : Touch p t) (hu : Touch p u) (hn : t ≠ u) (h0 : p ≠ 0) :
    code p = t*u := by
  rw [code,div_eq_iff (by simpa using h0)]
  exact (ht.axis_eq hu hn).symm


theorem axis_old (hg : General P) (hs : A ⊆ P) (hm : p ∈ P) (hn : -p ∈ P)
    (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hh : 0 < h) (he : Even h)
    (ha : OneLayer A h) (hl : (codes P).card+1 ≤ 2*A.card) :
    code p ∈ roots h := by
  have hpa : p ∉ A := fun hm => ho (roots_unit hh (ha.sub hm))
  have hax : code p ∈ codes P := by
    rw [←pole_code hp]
    exact code_sub_mem hn hm (fun e => hp (neg_eq_self.mp e))
  have hc : codes A ⊆ roots h := by
    rw [ha.dirs]
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    rwa [neg_one_mul,mem_roots hh,he.neg_pow,← mem_roots hh]
  by_contra hx
  have hf (x) (hx : x ∈ A) : fan p x ∈ (codes P).erase (code p) :=
    mem_erase.mpr ⟨axis_distinct hg hm hn hp (hs hx) (roots_unit hh (ha.sub hx)) ho,
      code_sub_mem (hs hx) hm (fun e => hpa (e ▸ hx))⟩
  have hs' : codes A ⊆ (codes P).erase (code p) :=
    fun x hx' => mem_erase.mpr ⟨fun e => hx (e ▸ hc hx'),codes_mono hs hx'⟩
  obtain ⟨T,ht,htc,hd⟩ := overlap (hg.fan_injective hm hs hpa) hf hs'
  obtain ⟨U,hU,B,hB,hu,_,_,hc'⟩ := charged hg hs hm ho hh ha ht hd
  have hr := card_sdiff_add_card_eq_card ha.sub
  rw [card_roots hh] at hr
  rw [ha.card hh,card_erase_of_mem hax] at htc
  have := card_le_card hB
  obtain ⟨t,ht',u,hu',hne⟩ := one_lt_card.mp (show 1 < U.card by omega)
  rw [(hu _ ht').code_eq (hu _ hu') hne hp] at hx
  exact hx (mul_mem_roots hh (ha.sub (hU ht')) (ha.sub (hU hu')))

theorem reflect_mul (hp : p ≠ 0) (hx : x ≠ 0) :
    code p / x * x = code p ∧ code p * conj p = p := by
  exact ⟨div_mul_cancel₀ _ hx,div_mul_cancel₀ _ (by simpa using hp)⟩

theorem Through.reflect (he : Through p x y) (hp : p ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    Through p (code p / x) (code p / y) := by
  obtain ⟨_,hc⟩ := reflect_mul hp hx
  unfold Through at he ⊢
  field_simp
  linear_combination code p*he + (code p-x*y)*hc

theorem second_contact (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (ht : Touch p t) (hu : ‖t‖ = 1) :
    Touch p (code p/t) ∧ t ≠ code p/t := by
  have ht0 := unit_ne hu
  obtain ⟨h,h'⟩ := reflect_mul hp ht0
  refine ⟨Through.reflect (x := t) (y := t) ht hp ht0 ht0,?_⟩
  intro e
  rw [←e] at h
  have he : p = t := by
    unfold Touch at ht
    linear_combination (ht-h'-conj p*h)/2
  exact ho (he.symm ▸ hu)

/-- The near-equality case still has two contacts. All but at most
one missing vertex occur on a secant from the pole to a retained vertex. -/
theorem paired_charges (hg : General P) (hs : A ⊆ P) (hm : p ∈ P) (hn : -p ∈ P)
    (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hh : 0 < h) (he : Even h)
    (ha : OneLayer A h) (hl : (codes P).card+1 ≤ 2*A.card) :
    (∃ t ∈ A, ∃ u ∈ A, t ≠ u ∧ Touch p t ∧ Touch p u) ∧
    ∃ B ⊆ roots h \ A, (∀ x ∈ B, ∃ y ∈ A, Through p x y) ∧
      ((roots h \ A) \ B).card ≤ 1 := by
  have hpa : p ∉ A := fun hm => ho (roots_unit hh (ha.sub hm))
  obtain ⟨T,ht,htc,hd⟩ := hg.fan_overlap hm hs hpa
  obtain ⟨U,hU,B,hB,hu,hb,hc,hc'⟩ := charged hg hs hm ho hh ha ht hd
  have hr := card_sdiff_add_card_eq_card ha.sub
  rw [card_roots hh] at hr
  rw [ha.card hh] at htc
  have hrem := card_sdiff_add_card_eq_card hB
  refine ⟨?_, B,hB,hb,by omega⟩
  by_cases h2 : 1 < U.card
  · obtain ⟨t,ht',u,hu',hne⟩ := one_lt_card.mp h2
    exact ⟨t,hU ht',u,hU hu',hne,hu _ ht',hu _ hu'⟩
  have hall := eq_of_subset_of_card_le hB (by omega)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨ht',hne⟩ := second_contact hp ho (hu _ ht) (roots_unit hh (ha.sub (hU ht)))
  have hx := axis_old hg hs hm hn hp ho hh he ha hl
  have he' : code p/t ∈ roots h := by
    rw [div_eq_mul_inv]
    exact mul_mem_roots hh hx (inv_mem_roots hh (ha.sub (hU ht)))
  refine ⟨t,hU ht,code p/t,?_,hne,hu _ ht,ht'⟩
  by_contra hmiss
  obtain ⟨y,hy,hy'⟩ := hb _ (hall.symm.subset (mem_sdiff.mpr ⟨he',hmiss⟩))
  exact hmiss ((through_unique ho (roots_unit hh he') hy' ht') ▸ hy)

end Chord

end Directions
