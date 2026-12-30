/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuDiameter

/-!
# Reflection restores the second endpoint
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord Polar
open scoped ComplexConjugate
variable {p q x y s t : ℂ} {h m : ℕ} {U : Finset ℂ}

/-- The bound descends without loss after excluding diametral endpoints. -/
theorem bound (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    (hits h p).card ≤ 13 := by
  induction h using Nat.strong_induction_on generalizing p with
  | ind h ih =>
    rcases Nat.even_or_odd h with he|he
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      rcases Nat.even_or_odd m with he|he
      · by_cases hs : 8 < (hits (2*m) p).card
        · obtain ⟨q,hq,hq',hle⟩ := Polar.halve (by omega) he ho hp hs
          exact hle.trans (ih m (by omega) (by omega) hq hq')
        omega
      exact twice_nondiameter he hp ho
    exact (odd_bound he hp ho).trans (by decide)

theorem diameter_iff (hx : ‖x‖ = 1) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    partner p x = -x ↔ x^2 = p / conj p := by
  have hn : conj p ≠ 0 := by simpa using hp
  rw [eq_div_iff hn]
  constructor
  · intro h
    have he := through_partner hx ho
    rw [h, Through] at he
    linear_combination -he
  intro he
  apply Through.partner_eq _ hx ho
  unfold Through
  linear_combination -he

theorem reflected (hp : p ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (he : Through p x y) :
    Through p ((p/conj p)/x) ((p/conj p)/y) := by
  have hn : conj p ≠ 0 := by simpa using hp
  let u := p/conj p
  have hu : u * conj p = p := div_mul_cancel₀ _ hn
  change p + (u/x)*(u/y)*conj p = u/x+u/y
  unfold Through at he
  field_simp
  linear_combination u*he + (u - x*y)*hu

theorem reflect_root (hm : 0 < m) (hd : (p / conj p)^m = -1) (hx : x ∈ roots (2*m)) :
    (p/conj p)/x ∈ roots (2*m) := by
  rw [mem_roots (by omega), div_pow, (mem_roots (by omega)).mp hx, div_one,
    mul_comm, pow_mul, hd]
  norm_num

theorem reflect_ends (hm : 0 < m) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hd : (p / conj p)^m = -1) (hs : Sign s) :
    (halfClass (ends (2*m) p) id m s).card ≤ (halfClass (ends (2*m) p) id m (-s)).card := by
  have hh : 0 < 2*m := by omega
  apply card_le_card_of_injOn (fun x => (p/conj p)/x)
  · intro x hx
    obtain ⟨h,hx'⟩ := mem_filter.mp hx
    obtain ⟨hr,hy⟩ := mem_filter.mp h
    have hu := roots_unit hh hr
    have he := reflected hp (unit_ne hu) (unit_ne (roots_unit hh hy)) (through_partner hu ho)
    have hw := reflect_root hm hd hr
    have hv := he.partner_eq (roots_unit hh hw) ho
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hw,?_⟩,?_⟩
    · rw [hv]
      exact reflect_root hm hd hy
    change x^m = s at hx'
    change ((p/conj p)/x)^m = -s
    rw [div_pow,hd,hx']
    rcases hs with rfl|rfl <;> norm_num
  intro x hx y hy e
  have hn : p/conj p ≠ 0 := div_ne_zero hp (by simpa using hp)
  change (p/conj p)/x = (p/conj p)/y at e
  rw [div_eq_mul_inv _ x, div_eq_mul_inv _ y] at e
  exact inv_injective (mul_left_cancel₀ hn e)

/-- When halving loses a diameter, reflection exchanges the two
half-classes. Their equal sizes save the second endpoint. -/
theorem loss (hm : 0 < m) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hd : (p / conj p)^m = -1) :
    ((roots (2*m)).filter fun x => partner p x ∈ roots (2*m)).card ≤ 12 := by
  have hh : 0 < 2*m := by omega
  have hi : ends (2*m) p ⊆ hits (2*m) p := by
    intro x hx
    obtain ⟨hr,hy⟩ := mem_filter.mp hx
    refine mem_hits.mpr ⟨hr,hy,?_⟩
    intro he
    have hc := (diameter_iff (roots_unit hh hr) hp ho).mp he
    rw [← hc, ← pow_mul, (mem_roots hh).mp hr] at hd
    norm_num at hd
  have hc := (card_le_card hi).trans (bound hh hp ho)
  have hl := reflect_ends hm hp ho hd (Or.inl rfl : Sign 1)
  have hr := reflect_ends hm hp ho hd (Or.inr rfl : Sign (-1))
  rw [neg_neg] at hr
  have he := cut (T := ends (2*m) p) (y := id) hm (fun _ h => (mem_filter.mp h).1)
  change (ends (2*m) p).card ≤ 12
  omega

end Directions.BandGap.Lift.Fu
