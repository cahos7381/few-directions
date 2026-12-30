/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedTail
public import Lift30.Thresholds.FixedTotient
/-!
# A primality criterion for the last exceptional degree-budget count
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

/-- At n=B+2 with saving 6, and at n=B+1 with saving 4, the
ordinary offset test gives the same divisors of B−1. -/
theorem ordinary_divisor (hm : 2*m+s=2*n)
    (ho : Offset n t s) : ∃ e, t=2*e ∧ e∣m := by
  have hd : 2*t ∣ 2*m+t := by
    obtain ⟨_,hd⟩ := ho
    rwa [show 2*m+t=2*n+t-s by omega]
  obtain ⟨k,hk⟩ := hd
  rw [mul_assoc] at hk
  have he : 2∣t := by omega
  obtain ⟨e,rfl⟩ := he
  have hd : e∣2*e*k := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hb : 2*e*k=m+e := by omega
  rw [hb] at hd
  exact ⟨e,rfl,(Nat.dvd_add_iff_left (dvd_refl _)).mpr hd⟩

theorem ordinary_offset (ho : Odd m) (hd : t∣m) (hm : 2*m+s=2*n) (hs : s≤2*t) :
    Offset n (2*t) s := by
  obtain ⟨k,hk⟩ := hd
  obtain ⟨j,hj⟩ := (Nat.odd_mul.mp (hk ▸ ho : Odd (t*k))).2
  rw [hj,mul_add,mul_one,mul_left_comm] at hk
  exact ⟨hs,j+1,by rw [mul_add,mul_one,mul_assoc,mul_assoc];omega⟩

theorem cap_divisor_criterion (hd : 0<d) :
    (∃ e, 3≤e ∧ e∣cap d-1 ∧ e.totient≤2*d) ↔ ¬(cap d-1).Prime := by
  have he := cap_strict hd
  constructor
  · rintro ⟨e,hl,hdiv,hu⟩ hp
    rcases (Nat.dvd_prime hp).mp hdiv with h|rfl
    · omega
    rw [Nat.totient_prime hp] at hu
    omega
  intro hp
  have h₁ := Nat.minFac_prime (by omega : cap d-1≠1)
  have hdv := Nat.minFac_dvd (cap d-1)
  have h₂ : Odd (cap d-1) := by
    rw [Nat.odd_iff]
    have := even_iff_two_dvd.mp (cap_even hd)
    omega
  have h₃ := h₂.of_dvd_nat hdv
  refine ⟨_,?_,hdv,(Nat.totient_le _).trans (factor_bound hd hp)⟩
  have := h₁.two_le
  obtain ⟨u,hu⟩ := h₃
  omega

theorem cap_ordinary (hd : 0<d) (hs : 4≤s) (hs' : s≤6)
    (hn : 2*(cap d-1)+s=2*n) :
    (∃ t, Eligible d t ∧ Offset n t s) ↔ ¬(cap d-1).Prime := by
  have ht := six_le_cap hd
  have he := even_iff_two_dvd.mp (cap_even hd)
  have ho : Odd (cap d-1) := by rw [Nat.odd_iff];omega
  rw [←cap_divisor_criterion hd]
  constructor
  · rintro ⟨t,⟨_,hφ⟩,hoff⟩
    obtain ⟨e,rfl,hdv⟩ := ordinary_divisor hn hoff
    have he' := ho.of_dvd_nat hdv
    rw [Nat.totient_two_mul_of_odd he'] at hφ
    obtain ⟨u,hu⟩ := he'
    exact ⟨e,by have := hoff.1;omega,hdv,hφ⟩
  rintro ⟨e,hl,hdv,hφ⟩
  have he' := ho.of_dvd_nat hdv
  exact ⟨_,⟨by omega,by rw [Nat.totient_two_mul_of_odd he'];exact hφ⟩,
    ordinary_offset ho hdv hn (by omega)⟩

theorem cap_six (hd : 0<d) :
    Affordable d (cap d+2) 6 ↔ ¬(cap d-1).Prime := by
  rw [←cap_ordinary hd (by decide : 4≤6) le_rfl
    (by have := six_le_cap hd;omega : 2*(cap d-1)+6=2*(cap d+2))]
  constructor
  · rintro ⟨t,ha,⟨_,_⟩|⟨_,_⟩|⟨_,ho⟩|⟨_,_⟩⟩ <;> first | omega | exact ⟨t,ha,ho⟩
  rintro ⟨t,ha,ho⟩
  exact ⟨t,ha,.inr (.inr (.inl ⟨by decide,ho⟩))⟩

theorem late_two (hd : 0<d) :
    LateBudget d (cap d+2) s ↔ Affordable d (cap d+2) s ∨ s=6 := by
  have he : Even (cap d+2) := (cap_even hd).add (by decide)
  constructor
  · rintro (h|⟨rfl,_⟩|⟨rfl,_⟩)
    · exact .inl h
    · exact .inl ⟨6,six_eligible hd,.inr (.inl ⟨rfl,even_iff_two_dvd.mp he,rfl⟩)⟩
    exact .inr rfl
  rintro (h|rfl)
  · exact .inl h
  exact .inr (.inr ⟨rfl,he,by simpa using cap_eligible hd⟩)

theorem late_one (hd : 0<d) :
    LateBudget d (cap d+1) s ↔ Affordable d (cap d+1) s ∨ s=4 := by
  have he := even_iff_two_dvd.mp (cap_even hd)
  constructor
  · rintro (h|⟨rfl,_⟩|⟨_,hh,_⟩)
    · exact .inl h
    · exact .inr rfl
    rw [even_iff_two_dvd] at hh
    omega
  rintro (h|rfl)
  · exact .inl h
  exact .inr (.inl ⟨rfl,.inl (by simpa using cap_eligible hd)⟩)

end Directions.BandGap.Lift.Drop
