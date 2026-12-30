/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Twelve

/-!
# Six non-diametral lines and seven lines in total

Tangent contacts count twice and ordinary endpoints once.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Fourteen

open Complex _root_.Fourteen.Torsion Chord Polar
open scoped ComplexConjugate
variable {p : ℂ} {m h : ℕ}

theorem halve_weight (hm : 0 < m) (he : Even m) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hs : 8 < (hits (2*m) p).card) :
    ∃ q : ℂ, q ≠ 0 ∧ ‖q‖ ≠ 1 ∧ weight p (hits (2*m) p) ≤ weight q (hits m q) := by
  obtain ⟨t,ht⟩ := same_coset hm he ho hs
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (hits (2*m) p).card by omega)
  have hh : 0 < 2*m := by omega
  have hu' := roots_unit hh (mem_hits.mp hu).1
  have hu₀ := unit_ne hu'
  let c := u⁻¹
  have hc : ‖c‖ = 1 := by rw [show c = u⁻¹ from rfl,norm_inv,hu',inv_one]
  have hcn := unit_ne hc
  have hq : ‖c*p‖ ≠ 1 := by rw [norm_mul,hc,one_mul]; exact ho
  have hd (x : ℂ) (hx : x^m = t) : c*x ∈ roots m := by
    rw [mem_roots hm,mul_pow,hx,←(ht u hu).1,←mul_pow]
    simp [c,hu₀]
  have hr (x : ℂ) (hx : x ∈ hits (2*m) p) : partner (c*p) (c*x) = c * partner p x := by
    have hx' := roots_unit hh (mem_hits.mp hx).1
    exact (Solo.rotate_through hc (through_partner hx' ho)).partner_eq
      (by rw [norm_mul,hc,hx',mul_one]) hq
  have hi (x) (hx : x ∈ hits (2*m) p) : c*x ∈ hits m (c*p) := by
    rw [mem_hits,hr x hx]
    refine ⟨hd x (ht x hx).1,hd _ (ht x hx).2,?_⟩
    rw [← mul_neg]
    exact fun he => (mem_hits.mp hx).2.2 (mul_left_cancel₀ hcn he)
  have hin := mul_right_injective₀ hcn
  refine ⟨c*p,mul_ne_zero hcn hp,hq,Nat.add_le_add (card_le_card_of_injOn _ hi hin.injOn)
    (card_le_card_of_injOn (c*·) ?_ hin.injOn)⟩
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hi x hx,by rw [hr x hx,he]⟩

theorem weighted_bound (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    weight p (hits h p) ≤ 12 := by
  induction h using Nat.strong_induction_on generalizing p with
  | ind h ih =>
    have ht := tangent_bound ho (T:=hits h p) (fun _ hx => roots_unit hh (mem_hits.mp hx).1)
    rcases Nat.even_or_odd h with he|he
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      rcases Nat.even_or_odd m with he|he
      · by_cases hs : 8 < (hits (2*m) p).card
        · obtain ⟨q,hq,hq',hle⟩ := halve_weight (by omega) he hp ho hs
          exact hle.trans (ih m (by omega) (by omega) hq hq')
        unfold weight
        omega
      exact weighted_twice he hp ho
    have := odd_bound he hp ho
    unfold weight
    omega

theorem twelve (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) : (hits h p).card ≤ 12 :=
  (Nat.le_add_right ..).trans (weighted_bound hh hp ho)

theorem weighted_all (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    weight p (ends h p) ≤ 14 := by
  have ht : ((ends h p).filter fun x => partner p x = x) ⊆
      (hits h p).filter fun x => partner p x = x := by
    intro x hx
    obtain ⟨h,he⟩ := mem_filter.mp hx
    obtain ⟨hx,hy⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_hits.mpr ⟨hx,hy,?_⟩,he⟩
    exact fun hd => unit_ne (roots_unit hh hx) (neg_eq_self.mp (hd.symm.trans he))
  have h₁ := ends_gap hh hp ho
  have h₂ := weighted_bound hh hp ho
  have h₃ := card_le_card ht
  unfold weight at *
  omega

theorem all_bound (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    ((roots h).filter fun x => partner p x ∈ roots h).card ≤ 14 :=
  (Nat.le_add_right ..).trans (weighted_all hh hp ho)

end Fourteen
