/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryWheel

/-!
# An axis avoiding all vertices gives at most three points per line
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open LinearBound Chord

namespace Wheel
open scoped ComplexConjugate

variable {a p x y z : ℂ} {h m : ℕ}

theorem along (hx : x = a * conj x) (hy : y = a * conj y) (hxy : x ≠ y)
    (hxz : x ≠ z) (he : Collinear ℝ ({x,y,z} : Set ℂ)) : z = a * conj z := by
  have hb : code (y - x) = a := by
    rw [code,div_eq_iff (by simpa only [map_ne_zero] using sub_ne_zero.mpr hxy.symm : conj (y - x) ≠ 0),map_sub]
    linear_combination hy - hx
  have hc : code (z - x) = a := ((collinear_iff_code hxy hxz).mp he).symm.trans hb
  rw [code,div_eq_iff (by simpa only [map_ne_zero] using sub_ne_zero.mpr hxz.symm : conj (z - x) ≠ 0),map_sub] at hc
  linear_combination hc + hx

theorem Valid.three (v : Valid h p) (hm : h = 2*m) (hc : (code p)^m ≠ 1) :
    LineBound (points h p) 3 := by
  intro Y hs he
  have hb : Y \ roots h ⊆ {0,-p,p} := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have hz := mem.mp (hs hx)
    simp only [mem_insert,mem_singleton]
    exact hz.imp id (fun q => q.imp id (fun t => t.resolve_right hn))
  have hk : (Y \ roots h).card ≤ 3 :=
    (card_le_card hb).trans ((card_insert_le ..).trans (Nat.succ_le_succ card_le_two))
  have hh : (Y ∩ roots h).card ≤ 2 :=
    (LineBound.of_general v.unit.general) _ inter_subset_right
      (he.subset (coe_subset.mpr inter_subset_left))
  have hn := card_sdiff_add_card_inter Y (roots h)
  by_contra! hl
  have hp : p = code p * conj p := (div_mul_cancel₀ p (by simpa using v.nz : conj p ≠ 0)).symm
  have hu (t : ℂ) (ht : t ∈ Y \ roots h) : t = code p * conj t := by
    have ht := hb ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · simp
    · rw [map_neg,mul_neg,hp.symm]
    exact hp
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (Y \ roots h).card by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Y ∩ roots h).card by omega)
  obtain ⟨hz,hz'⟩ := mem_inter.mp hz
  have hnz : x ≠ z := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hz')
  have hs' : Collinear ℝ ({x,y,z} : Set ℂ) := by
    apply he.subset
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl
    · exact (mem_sdiff.mp hx).1
    · exact (mem_sdiff.mp hy).1
    exact hz
  have he' : code z = code p :=
    (div_eq_iff (by simpa using unit_ne (v.unit _ hz') : conj z ≠ 0)).mpr
      (along (hu x hx) (hu y hy) hxy hnz hs')
  apply hc
  rw [←he',code_unit (v.unit _ hz'),←pow_mul,←hm]
  exact (mem_roots v.pos).mp hz'

/-- Two disjoint chords at a pole automatically put the pole off the circle. -/
theorem off_two {u v : ℂ} (hx : Through p x y) (hu : Through p u v)
    (h₁ : x ≠ u) (h₂ : x ≠ v) (h₃ : y ≠ u) (h₄ : y ≠ v) : ‖p‖ ≠ 1 := by
  intro hp
  have aux {s t : ℂ} (h : Through p s t) : p = s ∨ p = t := by
    rw [←sub_eq_zero,←sub_eq_zero (a := p) (b := t),←mul_eq_zero]
    unfold Through at h
    linear_combination p * h - s*t*unit_conj hp
  rcases aux hx with h|h <;> rcases aux hu with k|k
  · exact h₁ (h.symm.trans k)
  · exact h₂ (h.symm.trans k)
  · exact h₃ (h.symm.trans k)
  exact h₄ (h.symm.trans k)

end Wheel

end Directions.BandGap.Lift

