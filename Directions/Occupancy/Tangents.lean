module

public import Directions.Occupancy.Circle
public import Directions.Occupancy.Fan

/-!
# Charging shared directions to holes or tangencies

On a regular polygon, a direction of a chord through the vertex t singles
out its other endpoint z. If a new point p uses that direction at t, the
other endpoint must be absent unless z=t. A hole can be charged at most once,
and the tangency equation has at most two solutions.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open Grid

variable {A P T : Finset ℂ} {h : ℕ} {t z p : ℂ}

def partner (p t : ℂ) := -fan p t / t

theorem partner_mem (h0 : 0 < h) (ht : t ∈ roots h) (hd : fan p t ∈ layer h (-1)) :
    partner p t ∈ roots h := by
  obtain ⟨u, hu, he⟩ := mem_image.mp hd
  unfold partner
  rw [← he, neg_one_mul, neg_neg, div_eq_mul_inv]
  exact mul_mem_roots h0 hu (inv_mem_roots h0 ht)

theorem partner_eq (ht : ‖t‖ = 1) (p : ℂ) : -(t * partner p t) = fan p t := by
  rw [partner, mul_div_cancel₀ _ (unit_ne ht), neg_neg]

theorem incidence (ht : ‖t‖ = 1) (hne : t ≠ p) :
    p + partner p t * t * conj p = t + partner p t := by
  have he := partner_eq ht p
  rw [fan, code, eq_div_iff (show conj (t - p) ≠ 0 by simpa only [map_ne_zero] using sub_ne_zero.mpr hne), map_sub] at he
  linear_combination he + partner p t * unit_conj ht

theorem injective (hn : ‖p‖ ≠ 1) (h0 : 0 < h) (hs : T ⊆ roots h)
    (hd : ∀ t ∈ T, fan p t ∈ layer h (-1)) :
    Set.InjOn (partner p) (T : Set ℂ) := by
  intro x hx y hy he
  have ux := roots_unit h0 (hs hx)
  have uy := roots_unit h0 (hs hy)
  have hu := roots_unit h0 (partner_mem h0 (hs hy) (hd _ hy))
  have a := incidence ux (show x ≠ p by rintro rfl; exact hn ux)
  have b := incidence uy (show y ≠ p by rintro rfl; exact hn uy)
  rw [he] at a
  have hc : partner p y * conj p - 1 ≠ 0 := by
    intro hz
    have ha := congrArg norm (sub_eq_zero.mp hz)
    rw [norm_mul, hu, norm_conj, norm_one, one_mul] at ha
    exact hn ha
  apply mul_left_cancel₀ hc
  linear_combination a - b

theorem partner_missing (hg : General P) (hs : A ⊆ P) (hp : p ∈ P)
    (hn : p ∉ A) (hu : ∀ t ∈ A, ‖t‖ = 1) (ht : t ∈ A)
    (hne : partner p t ≠ t) : partner p t ∉ A := by
  intro hm
  have htp : t ≠ p := by rintro rfl; exact hn ht
  have hzp : partner p t ≠ p := fun he => hn (he ▸ hm)
  apply hg _ (hs ht) _ (hs hm) _ hp hne.symm htp hzp
  rw [collinear_iff_code hne.symm htp, code_sub_swap p t,
    code_chord (hu _ hm) (hu _ ht) hne, mul_comm]
  exact partner_eq (hu _ ht) _

theorem tangent_bound (hn : ‖p‖ ≠ 1) (hu : ∀ t ∈ T, ‖t‖ = 1) :
    (T.filter fun t => partner p t = t).card ≤ 2 := by
  have he (x : ℂ) (hx : x ∈ T.filter fun t => partner p t = t) :
      conj p * x ^ 2 + (-2) * x + p = 0 := by
    obtain ⟨hxT, he⟩ := mem_filter.mp hx
    have ha := incidence (hu _ hxT) (show x ≠ p by rintro rfl; exact hn (hu _ hxT))
    rw [he] at ha
    linear_combination ha
  by_contra! hc
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp hc
  have := (quadratic_vanish hxy hxz hyz (he _ hx) (he _ hy) (he _ hz)).2.1
  norm_num at this

theorem overlap_bound (hg : General P) (hs : A ⊆ P) (hp : p ∈ P) (hn : ‖p‖ ≠ 1)
    (h0 : 0 < h) (ha : A ⊆ roots h)
    (ht : T ⊆ A) (hd : ∀ t ∈ T, fan p t ∈ layer h (-1)) :
    T.card + A.card ≤ h + 2 := by
  have hu (t : ℂ) (hm : t ∈ A) := roots_unit h0 (ha hm)
  have hpa : p ∉ A := fun h => hn (hu p h)
  let B := T.filter fun t => ¬partner p t = t
  have hb : B ⊆ T := filter_subset _ _
  have hi := injective hn h0 (ht.trans ha) hd
  have hx : B.image (partner p) ⊆ roots h \ A := by
    intro x hx
    obtain ⟨t, hm, rfl⟩ := mem_image.mp hx
    exact mem_sdiff.mpr ⟨partner_mem h0 (ha (ht (hb hm))) (hd _ (hb hm)),
      partner_missing hg hs hp hpa hu (ht (hb hm)) (mem_filter.mp hm).2⟩
  have hl := card_le_card hx
  rw [card_image_of_injOn (hi.mono (show (B : Set ℂ) ⊆ T from hb))] at hl
  have hc := card_sdiff_add_card_eq_card ha
  rw [card_roots h0] at hc
  have hj := tangent_bound hn (fun _ hh => hu _ (ht hh))
  have := card_filter_add_card_filter_not (s := T) (fun t => partner p t = t)
  unfold B at hl
  omega

end Chord

theorem one_layer_external {P A : Finset ℂ} {h : ℕ} {p : ℂ}
    (hg : General P) (hs : A ⊆ P) (hp : p ∈ P) (hn : ‖p‖ ≠ 1)
    (h0 : 0 < h) (ha : OneLayer A h) :
    2 * A.card ≤ (codes P).card + 2 := by
  have hpa : p ∉ A := fun h => hn (roots_unit h0 (ha.sub h))
  obtain ⟨T, ht, hc, hd⟩ := hg.fan_overlap hp hs hpa
  rw [ha.card h0] at hc
  rw [ha.dirs] at hd
  have := Chord.overlap_bound hg hs hp hn h0 ha.sub ht hd
  omega

end Directions
