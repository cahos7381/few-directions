/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuLoss

/-!
# The sharp uniform endpoint bound
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord Polar
open scoped ComplexConjugate
variable {p q x y s t : ℂ} {h m : ℕ} {U : Finset ℂ}

theorem ends_gap (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    (ends h p).card ≤ (hits h p).card + 2 := by
  let D := (ends h p).filter fun x => partner p x = -x
  have hd : D.card ≤ 2 := by
    apply Form.line_zero (x := id) (a := 1) (b := -(p/conj p)) one_ne_zero
      (by decide) Function.injective_id.injOn
    intro x hx
    obtain ⟨h,hx⟩ := mem_filter.mp hx
    have hr := roots_unit hh (mem_filter.mp h).1
    rw [id_eq, one_mul, (diameter_iff hr hp ho).mp hx, add_neg_cancel]
  have ht : ends h p ⊆ hits h p ∪ D := by
    intro x hx
    by_cases he : partner p x = -x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,he⟩)
    obtain ⟨hr,hy⟩ := mem_filter.mp hx
    exact mem_union_left _ (mem_hits.mpr ⟨hr,hy,he⟩)
  exact (card_le_card ht).trans ((card_union_le ..).trans (Nat.add_le_add_left hd _))

theorem halve_ends (hm : 0 < m) (he : Even m) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hs : 8 < (hits (2*m) p).card) :
    (ends (2*m) p).card ≤ 14 ∨
    ∃ q : ℂ, q ≠ 0 ∧ ‖q‖ ≠ 1 ∧ (ends (2*m) p).card ≤ (ends m q).card := by
  obtain ⟨t,ht⟩ := same_coset hm he ho hs
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (hits (2*m) p).card by omega)
  have hh : 0 < 2*m := by omega
  have hu' := roots_unit hh (mem_hits.mp hu).1
  have hu₀ := unit_ne hu'
  let c := u⁻¹
  have hc : ‖c‖ = 1 := by rw [show c = u⁻¹ from rfl,norm_inv,hu',inv_one]
  have hcn := unit_ne hc
  have hq : ‖c*p‖ ≠ 1 := by rw [norm_mul,hc,one_mul]; exact ho
  have hq₀ := mul_ne_zero hcn hp
  have hd (x : ℂ) (hx : x^m = t) : c*x ∈ roots m := by
    rw [mem_roots hm,mul_pow,hx,←(ht u hu).1,←mul_pow]
    simp [c,hu₀]
  have hr (x) (hx : x ∈ roots (2*m)) : partner (c*p) (c*x) = c * partner p x :=
    (Solo.rotate_through hc (through_partner (roots_unit hh hx) ho)).partner_eq
      (by rw [norm_mul,hc,roots_unit hh hx,mul_one]) hq
  have hit_incl (x) (hx : x ∈ hits (2*m) p) : c*x ∈ ends m (c*p) := by
    rw [ends,mem_filter,hr x (mem_hits.mp hx).1]
    exact ⟨hd x (ht x hx).1,hd _ (ht x hx).2⟩
  by_cases hb : ∀ x ∈ ends (2*m) p, c*x ∈ ends m (c*p)
  · right
    exact ⟨_,hq₀,hq,card_le_card_of_injOn (c*·) hb (mul_right_injective₀ hcn).injOn⟩
  left
  push Not at hb
  obtain ⟨x,hx,hb⟩ := hb
  obtain ⟨hx,hy⟩ := mem_filter.mp hx
  have hdiam : partner p x = -x := by
    by_contra he'
    exact hb (hit_incl x (mem_hits.mpr ⟨hx,hy,he'⟩))
  have hw : partner (c*p) (c*x) = -(c*x) := by rw [hr x hx,hdiam,mul_neg]
  have hxr : c*x ∈ roots (2*m) := by
    rw [mem_roots hh,mul_pow,(mem_roots hh).mp hx]
    simp [c,(mem_roots hh).mp (mem_hits.mp hu).1]
  have hl : (c*x)^m = -1 := by
    apply (half_sign hm hxr).resolve_left
    intro hv
    apply hb
    rw [ends, mem_filter, hw, mem_roots hm, mem_roots hm, he.neg_pow, hv]
    exact ⟨rfl,rfl⟩
  have ht := (diameter_iff (roots_unit hh hxr) hq₀ hq).mp hw
  have hle := card_le_card_of_injOn (fun x => c*x) hit_incl (mul_right_injective₀ hcn).injOn
  obtain ⟨k,hk⟩ := even_iff_two_dvd.mp he
  have hl' : ((c*p)/conj (c*p))^k = -1 := by rw [← ht, ← pow_mul, ← hk, hl]
  have he' : (ends m (c*p)).card ≤ 12 := by
    rw [hk]
    exact loss (by omega) hq₀ hq hl'
  have := ends_gap hh hp ho
  omega

/-- The sharp bound, including both endpoints of every diameter and
one endpoint per tangent. -/
theorem all_bound (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    ((roots h).filter fun x => partner p x ∈ roots h).card ≤ 14 := by
  change (ends h p).card ≤ 14
  induction h using Nat.strong_induction_on generalizing p with
  | ind h ih =>
    rcases Nat.even_or_odd h with he|he
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      rcases Nat.even_or_odd m with he|he
      · by_cases hs : 8 < (hits (2*m) p).card
        · rcases halve_ends (by omega) he hp ho hs with hd|⟨q,hq,hq',hle⟩
          · exact hd
          exact hle.trans (ih m (by omega) (by omega) hq hq')
        have := ends_gap hh hp ho
        omega
      exact (ends_sample hh hp ho).twice he
    exact ((ends_sample hh hp ho).odd he).trans (by decide)

end Directions.BandGap.Lift.Fu
