/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryNear
public import Lift30.Torsion.FuSufficient

/-!
# The shifted polygon is extremal exactly at the secondary radii
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Wheel

open LinearBound Chord
open scoped ComplexConjugate

variable {h m : ℕ} {p u r : ℂ}

namespace Shift

theorem incompatible (hg : Fu.Golden r) (hs : Fu.Secondary r) : False := by
  obtain ⟨z,hz,he⟩ := hs
  have hn := hz.ne_zero (by decide)
  unfold Fu.Golden at hg
  have hq : (2-z-z⁻¹)^2-3*(2-z-z⁻¹)+1=0 := by
    rcases he with he|he
    · rw [← he]
      linear_combination hg
    linear_combination (2-z-z⁻¹)^2*hg - (r^2*(2-z-z⁻¹)+1-3*(2-z-z⁻¹))*he
  have hf : z^4-z^3+z^2-z+1=0 := by
    field_simp at hq
    linear_combination hq
  have hv : z^10 = 1 := by
    linear_combination (z^5-1)*(z+1)*hf
  have := hz.dvd_of_pow_eq_one 10 hv
  omega

structure Row (h : ℕ) (u r : ℂ) : Prop where
  pos : 0 < h
  even : Even h
  unit : ‖u‖ = 1
  power : u^h = -1
  real : conj r = r
  nz : r ≠ 0
  off : ‖r‖ ≠ 1

namespace Row
variable (a : Row h u r)
include a

theorem pole : ‖u*r‖ ≠ 1 := by rw [norm_mul,a.unit,one_mul]; exact a.off

theorem axis : code (u*r) = u^2 := by
  rw [code_mul,code_unit a.unit,code,a.real,div_self a.nz,mul_one]

theorem proper (x) (hx : x ∈ roots h) : partner (u*r) x ≠ -x := by
  intro e
  have ht := (Fu.diameter_iff (roots_unit a.pos hx) (mul_ne_zero (unit_ne a.unit) a.nz) a.pole).mp e
  change x^2 = code (u*r) at ht
  rw [a.axis] at ht
  rw [mem_roots a.pos] at hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h|h
  · rw [h,a.power] at hx;norm_num at hx
  rw [h,a.even.neg_pow,a.power] at hx
  norm_num at hx

theorem upper : (ends h (u*r)).card ≤ 12 :=
  nondiameter a.pos (mul_ne_zero (unit_ne a.unit) a.nz) a.pole
    (fun x hx => a.proper x (mem_filter.mp hx).1)

theorem pullback (hc : (ends h (u*r)).card = 12) :
    Fu.RealHits r (Polar.hits (2*h) r) ∧ ∀ x ∈ Polar.hits (2*h) r, x^h = -1 := by
  have hh : 0 < 2*h := by have := a.pos;omega
  have hn := unit_ne a.unit
  have hu : ‖u⁻¹‖ = 1 := by rw [norm_inv,a.unit,inv_one]
  have he (x) (hx : x ∈ roots h) : (u⁻¹*x)^h = -1 := by
    rw [mul_pow,inv_pow,a.power,(mem_roots a.pos).mp hx]
    norm_num
  have hm (x) (hx : x ∈ roots h) : u⁻¹*x ∈ roots (2*h) := by
    rw [mem_roots hh,Nat.mul_comm,pow_mul,he _ hx]
    norm_num
  have hs : (ends h (u*r)).image (u⁻¹*·) = Polar.hits (2*h) r := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
    · intro x hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      have ht := Solo.rotate_through hu (through_partner (roots_unit a.pos hx) a.pole)
      rw [inv_mul_cancel_left₀ hn] at ht
      rw [Polar.mem_hits,ht.partner_eq (roots_unit hh (hm _ hx)) a.off,← mul_neg]
      exact ⟨hm _ hx,hm _ hy,(mul_right_injective₀ (inv_ne_zero hn)).ne (a.proper _ hx)⟩
    rw [card_image_of_injective _ (mul_right_injective₀ (inv_ne_zero hn)),hc]
    exact Fu.twelve hh a.nz a.off
  have hc' : (Polar.hits (2*h) r).card = 12 := by
    rw [← hs,card_image_of_injective _ (mul_right_injective₀ (inv_ne_zero hn)),hc]
  refine ⟨⟨a.real,a.nz,a.off,hc',fun _ hx => roots_unit hh (Polar.mem_hits.mp hx).1,
    fun _ hx => (Fu.swap_hit hh a.off hx).1,fun _ hx => (Polar.mem_hits.mp hx).2.2,?_⟩,?_⟩
  · intro x hx
    obtain ⟨hu,hv,hd⟩ := Polar.mem_hits.mp hx
    have hr := Fu.reflected a.nz (unit_ne (roots_unit hh hu)) (unit_ne (roots_unit hh hv))
      (through_partner (roots_unit hh hu) a.off)
    rw [a.real,div_self a.nz,one_div,one_div] at hr
    have h₁ := inv_mem_roots hh hu
    rw [Polar.mem_hits,hr.partner_eq (roots_unit hh h₁) a.off,← inv_neg]
    exact ⟨h₁,inv_mem_roots hh hv,inv_injective.ne hd⟩
  rw [← hs]
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact he _ (mem_filter.mp hx).1

theorem push (g : Fu.RealHits r (Polar.hits (2*h) r))
    (he : ∀ x ∈ Polar.hits (2*h) r, x^h = -1) : (ends h (u*r)).card = 12 := by
  refine le_antisymm a.upper ?_
  rw [← g.size]
  have hr (x) (hx : x ∈ Polar.hits (2*h) r) : u*x ∈ roots h := by
    rw [mem_roots a.pos,mul_pow,a.power,he _ hx];norm_num
  apply card_le_card_of_injOn (u*·) _ (mul_right_injective₀ (unit_ne a.unit)).injOn
  intro x hx
  have ht := Solo.rotate_through a.unit (through_partner (g.unit x hx) a.off)
  rw [mem_coe,ends,mem_filter,ht.partner_eq (roots_unit a.pos (hr _ hx)) a.pole]
  exact ⟨hr _ hx,hr _ (g.partner _ hx)⟩

theorem twelve_iff : (ends h (u*r)).card = 12 ↔
    ∃ m : ℕ, h = 2*m ∧ Odd m ∧ 15 ∣ m ∧ Fu.Secondary r := by
  obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp a.even
  have hm : 0 < m := by have := a.pos;omega
  constructor
  · intro hc
    obtain ⟨g,he⟩ := a.pullback hc
    have ho : Odd m := by
      by_contra hno
      obtain ⟨s,hs,ht⟩ := g.half hm (Nat.not_odd_iff_even.mp hno) he
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Polar.hits (2*(2*m)) r).card by rw [g.size];decide)
      have hx' := he _ hx
      rw [Nat.mul_comm,pow_mul,ht _ hx] at hx'
      rcases hs with rfl|rfl <;> norm_num at hx'
    have hn : Fu.Normal m (-1) r _ := ⟨ho,g.real,g.nz,g.off,g.size,he,g.partner,g.proper,g.reflect⟩
    exact ⟨m,rfl,ho,hn.secondary⟩
  rintro ⟨n,he,ho,hd,hs⟩
  have he' : n=m := by omega
  subst n
  have hh : 0 < 2*(2*m) := by omega
  have hd' : 60 ∣ 2*(2*m) := Nat.mul_dvd_mul_left 2 (Nat.mul_dvd_mul_left 2 hd)
  have hg := Fu.fourteen_real hh a.real (Or.inr ⟨hd',hs⟩)
  have g := Fu.real_hits hh a.real a.nz a.off hg
  obtain ⟨s,hs',ht⟩ := g.half a.pos a.even (e:=1)
    (fun _ hx => (mem_roots hh).mp (Polar.mem_hits.mp hx).1)
  rcases hs' with rfl|rfl
  · have hn : Fu.Normal m 1 r _ := ⟨ho,g.real,g.nz,g.off,g.size,ht,g.partner,g.proper,g.reflect⟩
    exact (incompatible hn.golden.2 hs).elim
  exact a.push g ht

end Row
end Shift


end Wheel

end Directions.BandGap.Lift

