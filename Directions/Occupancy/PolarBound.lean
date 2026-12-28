module

public import Directions.Occupancy.PolarSigns

/-!
# At most sixteen non-diametral endpoints at a noncentral point

The argument uses only rank-one elimination and cyclotomic conjugation.
An order divisible by four either gives a quadratic bound in each
of four groups, or all endpoints belong to one coset of the half-order
subgroup. Diameters are removed at the outset, including in the descent.

-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord

variable {p x y : ℂ} {h m : ℕ}

theorem same_coset (hm : 0 < m) (he : Even m) (ho : ‖p‖ ≠ 1)
    (hs : 8 < (hits (2*m) p).card) :
    ∃ t : ℂ, ∀ x ∈ hits (2*m) p, x^m = t ∧ (partner p x)^m = t := by
  have hh : 0 < 2*m := by omega
  have hc : (m+1).Coprime (2*m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_two_right,Nat.odd_iff]
      rw [Nat.even_iff] at he
      omega
    rw [Nat.coprime_self_add_left];exact Nat.coprime_one_left _
  obtain ⟨A,B,h⟩ := transfer hh ho hc (by omega)
  obtain ⟨s,t,h₁,h₂,S,hS,hl,hf⟩ := block hm p
  have hn : s ≠ 0 := by intro e;simp [e] at h₁
  obtain ⟨_,rfl,rfl⟩ := quadratic_case (A := A) (B := B) hh ho hn h₂ hS (by omega)
    (fun x hx => by simpa only [pow_succ,(hf x hx).1,(hf x hx).2] using h x (hS hx))
  refine ⟨t,?_⟩
  intro x hx
  obtain ⟨hr,hu,hv⟩ := mem_hits.mp hx
  exact sign_pinned h₂ (unit_ne (roots_unit hh hr)) (unit_ne (roots_unit hh hu)) hv
    (half_sign hm hr) (half_sign hm hu) (hit_chord hh ho hx) (h x hx) ho

theorem halve (hm : 0 < m) (he : Even m) (ho : ‖p‖ ≠ 1)
    (hp : p ≠ 0) (hs : 8 < (hits (2*m) p).card) :
    ∃ q : ℂ, q ≠ 0 ∧ ‖q‖ ≠ 1 ∧ (hits (2*m) p).card ≤ (hits m q).card := by
  obtain ⟨t,ht⟩ := same_coset hm he ho hs
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (hits (2*m) p).card by omega)
  have hh : 0 < 2*m := by omega
  have hu' := roots_unit hh (mem_hits.mp hu).1
  have hu₀ := unit_ne hu'
  let c := u⁻¹
  have hc : ‖c‖ = 1 := by rw [show c = u⁻¹ from rfl,norm_inv,hu',inv_one]
  have hq : ‖c*p‖ ≠ 1 := by rw [norm_mul,hc,one_mul];exact ho
  have hd (x : ℂ) (hx : x^m = t) : c*x ∈ roots m := by
    rw [mem_roots hm,mul_pow,hx,←(ht u hu).1,←mul_pow]
    simp [c,hu₀]
  have hsub : (hits (2*m) p).image (c*·) ⊆ hits m (c*p) := by
    apply image_subset_iff.mpr
    intro x hx
    have hxr := hd x (ht x hx).1
    have hr := Solo.rotate_through hc (hit_chord hh ho hx)
    rw [mem_hits,hr.partner_eq (roots_unit hm hxr) hq]
    refine ⟨hxr,hd _ (ht x hx).2,?_⟩
    rw [←mul_neg]
    exact (mul_right_injective₀ (unit_ne hc)).ne (mem_hits.mp hx).2.2
  have hle := card_le_card hsub
  rw [card_image_of_injective _ (mul_right_injective₀ (unit_ne hc))] at hle
  exact ⟨_,mul_ne_zero (unit_ne hc) hp,hq,hle⟩

theorem odd_bound (he : Odd h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    (hits h p).card ≤ 4 := by
  by_contra! hs
  have hh : 0 < h := by obtain ⟨k,hk⟩ := he;omega
  obtain ⟨A,B,h⟩ := transfer hh ho (Nat.coprime_two_left.mpr he) (by omega)
  apply hs.not_ge
  exact quartic_case (A := A) (B := B) (t := 1) hh hp ho one_ne_zero (Subset.refl _)
    (fun x hx => by simpa only [one_mul] using h x hx)

/-- A uniform bound for the vertices on chords through a fixed pole.
Tangencies are allowed and contribute one vertex each. -/
theorem bound (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) : (hits h p).card ≤ 16 := by
  induction h using Nat.strong_induction_on generalizing p with
  | ind h ih =>
    rcases Nat.even_or_odd h with he|he
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      rcases Nat.even_or_odd m with he|he
      · by_cases hs : 8 < (hits (2*m) p).card
        · obtain ⟨q,hq,hq',hle⟩ := halve (by omega) he ho hp hs
          exact hle.trans (ih m (by omega) (by omega) hq hq')
        omega
      exact twice_odd he hp ho
    exact (odd_bound he hp ho).trans (by decide)

/-- Without the non-diametral restriction at most two more can occur. -/
theorem all_bound (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    ((roots h).filter fun x => partner p x ∈ roots h).card ≤ 18 := by
  let S := (roots h).filter fun x => partner p x = -x
  have hS : S.card ≤ 2 := by
    by_contra! h
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp h
    have hq (x) (hx : x ∈ S) : conj p*x^2+0*x+(-p) = 0 := by
      have hc := through_partner (roots_unit hh (mem_filter.mp hx).1) ho
      rw [(mem_filter.mp hx).2,Through] at hc
      linear_combination -hc
    have := (Grid.quadratic_vanish hxy hxz hyz (hq _ hx) (hq _ hy) (hq _ hz)).2.2
    exact hp (neg_eq_zero.mp this)
  have ht : ((roots h).filter fun x => partner p x ∈ roots h) ⊆ hits h p ∪ S := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    by_cases he : partner p x = -x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,he⟩)
    exact mem_union_left _ (mem_hits.mpr ⟨hx,hy,he⟩)
  exact (card_le_card ht).trans ((card_union_le ..).trans (Nat.add_le_add (bound hh hp ho) hS))

end Polar

end Directions
