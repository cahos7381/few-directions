/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryAxes
public import Lift30.Background.Structure.StableParity

/-!
# Counting fresh directions with or without a diametral chord
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Chord LinearBound

namespace Wheel

/-- The three finite estimates on torsion chords used by the geometric argument. -/
structure Ceiling : Prop where
  all_bound : ∀ {h : ℕ} {p : ℂ}, 0 < h → p ≠ 0 → ‖p‖ ≠ 1 → (ends h p).card ≤ 14
  bound : ∀ {h : ℕ} {p : ℂ}, 0 < h → p ≠ 0 → ‖p‖ ≠ 1 → (Polar.hits h p).card ≤ 13
  loss : ∀ {m : ℕ} {p : ℂ}, 0 < m → p ≠ 0 → ‖p‖ ≠ 1 → (code p)^m = -1 →
    (ends (2*m) p).card ≤ 12

open scoped ComplexConjugate
variable {P A T U : Finset ℂ} {h : ℕ} {p x : ℂ}

theorem axis_code {y : ℂ} (hx : x = code p * conj x)
    (hy : y = code p * conj y) (hne : x ≠ y) : code (x-y) = code p := by
  rw [code,div_eq_iff (by simpa only [map_ne_zero] using sub_ne_zero.mpr hne :
    conj (x-y) ≠ 0),map_sub]
  linear_combination hx - hy

theorem axis_vertex (hp : p ≠ 0) (hx : ‖x‖ = 1) (ho : ‖p‖ ≠ 1)
    (he : fan p x = code p) : x^2 = code p := by
  have hn : x ≠ p := fun e => ho (e ▸ hx)
  have hq : p = code p * conj p := (div_mul_cancel₀ p (by simpa using hp : conj p ≠ 0)).symm
  rw [fan,code,div_eq_iff (by simpa only [map_ne_zero] using sub_ne_zero.mpr hn :
    conj (x-p) ≠ 0),map_sub] at he
  rw [←code_unit hx,code,div_eq_iff (by simpa using unit_ne hx : conj x ≠ 0)]
  linear_combination he + hq

/-- Only directions contributed by hit endpoints can fail to be fresh. -/
theorem fan_budget (hh : 0 < h) (ho : ‖p‖ ≠ 1) (ht : T ⊆ roots h)
    (hf : T.image (fan p) ⊆ codes P) (hu : U ⊆ codes P)
    (he : ∀ x ∈ T, fan p x ∈ U → x ∈ ends h p) :
    U.card + T.card ≤ (codes P).card + (ends h p).card := by
  let S := T \ ends h p
  have hi : Set.InjOn (fan p) ↑S := by
    intro x hx y hy hxy
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have hy := (mem_sdiff.mp hy).1
    by_contra! hne
    apply hn
    have h₁ := roots_unit hh (ht hx)
    have h₂ := roots_unit hh (ht hy)
    have hv := fan_chord (p := p) (x := x) (y := y)
      (fun h => ho (h.symm ▸ h₁)) (fun h => ho (h.symm ▸ h₂)) hne hxy
    rw [code_chord h₂ h₁ hne.symm] at hv
    rw [ends,mem_filter,and_iff_right (ht hx),partner,hv,neg_neg,
      mul_div_cancel_right₀ _ (unit_ne h₁)]
    exact ht hy
  have hd : Disjoint U (S.image (fan p)) := by
    apply disjoint_left.mpr
    intro d hd hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact hn (he x hx hd)
  have hc := card_le_card (union_subset hu ((image_mono (fan p)
    (show S ⊆ T from sdiff_subset)).trans hf))
  rw [card_union_of_disjoint hd,card_image_of_injOn hi] at hc
  have hb := card_sdiff_add_card_inter T (ends h p)
  have hl : (T ∩ ends h p).card ≤ (ends h p).card := card_le_card inter_subset_right
  unfold S at hc
  omega

theorem base_count (hh : 0 < h) (ha : OneLayer A h) (hs : A ⊆ P)
    (ho : ‖p‖ ≠ 1) (ht : T ⊆ roots h) (hf : T.image (fan p) ⊆ codes P) :
    h + T.card ≤ (codes P).card + (ends h p).card := by
  conv_lhs => rw [←ha.card hh]
  apply fan_budget hh ho ht hf (codes_mono hs)
  intro x hx hd
  rw [ha.dirs] at hd
  exact mem_filter.mpr ⟨ht hx,partner_mem hh (ht hx) hd⟩

theorem Ceiling.count_away (e : Ceiling) (hh : 0 < h) (he : Even h)
    (ha : OneLayer A h) (hs : A ⊆ P) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (ht : T ⊆ roots h)
    (hf : T.image (fan p) ⊆ codes P) (hd : code p ∈ codes P)
    (hno : ¬∃ x ∈ roots h, x^2 = code p) :
    h + T.card ≤ (codes P).card + 12 := by
  by_cases hc : code p ∈ roots h
  · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
    have hl : (code p)^m = -1 := by
      apply (Polar.half_sign (by omega) hc).resolve_left
      intro h₁
      let x := ‖p‖⁻¹ • p
      have hx' : ‖x‖ = 1 := by
        rw [show x = ‖p‖⁻¹ • p from rfl,norm_smul,norm_inv,norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
      have hx : x^2 = code p := (code_unit hx').symm.trans
        (code_smul p (inv_ne_zero (norm_ne_zero_iff.mpr hp)))
      exact hno ⟨x,(mem_roots hh).mpr (by rw [pow_mul,hx,h₁]),hx⟩
    exact (base_count hh ha hs ho ht hf).trans (Nat.add_le_add_left (e.loss (by omega) hp ho hl) _)
  have hl : ends h p ⊆ Polar.hits h p := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    refine Polar.mem_hits.mpr ⟨hx,hy,?_⟩
    intro h
    apply hno
    refine ⟨x,hx,?_⟩
    have hz := through_partner (roots_unit hh hx) ho
    rw [h,Through] at hz
    rw [code,eq_div_iff (by simpa using hp : conj p ≠ 0)]
    linear_combination -hz
  have hb : (ends h p).card ≤ 13 := (card_le_card hl).trans (e.bound hh hp ho)
  have hu : insert (code p) (codes A) ⊆ codes P := insert_subset hd (codes_mono hs)
  have h₁ := fan_budget hh ho ht hf hu (by
    intro x hx h
    have ht' := ht hx
    rcases mem_insert.mp h with h|h
    · exact (hno ⟨x,ht',axis_vertex hp (roots_unit hh ht') ho h⟩).elim
    rw [ha.dirs] at h
    exact mem_filter.mpr ⟨ht',partner_mem hh ht' h⟩)
  rw [card_insert_of_notMem (by rwa [Trim.old hh he ha]),ha.card hh] at h₁
  omega

end Wheel

end Directions.BandGap.Lift

