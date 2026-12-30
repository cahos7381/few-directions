/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedPrime
/-!
# The penultimate exception and the two odd divisors
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

/-- The odd part has two nontrivial factors, with repetition allowed. -/
def OddPair (t : ℕ) : Prop :=
  ∃ u v k : ℕ, 1<u ∧ Odd u ∧ 1<v ∧ Odd v ∧ t=u*(v*k)

theorem odd_pair_iff (hd : 0<d) :
    (∃ t, Eligible d t ∧ TwinOrder t ∧ Offset (cap d+1) t 2) ↔ OddPair (cap d) := by
  have hB := six_le_cap hd
  constructor
  · rintro ⟨t,ha,⟨he,v,hv,ho,hdiv⟩,hoff⟩
    have ht := ha.1
    have hb := ha.le_cap
    obtain ⟨k,hk,_,hk'⟩ := (offset_iff (by omega) (by omega)).mp hoff
    have hk₂ : 2≤k := by
      by_contra! hh
      rw [show k=1 by omega,show 2*1-1=1 by decide,one_mul] at hk'
      omega
    obtain ⟨e,rfl⟩ := even_iff_two_dvd.mp he
    have he' : v∣e := (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left hdiv
    obtain ⟨j,rfl⟩ := he'
    rw [mul_left_comm] at hk'
    exact ⟨2*k-1,v,j,by omega,by rw [Nat.odd_iff];omega,hv,ho,by omega⟩
  rintro ⟨u,v,k,hu,ho,hv,hv',he⟩
  have hx := (cap_eligible hd).2
  rw [he] at hx
  have hu' : 2≤u.totient := by
    have h₁ : 2<u := by obtain ⟨a,ha⟩ := ho;omega
    have := Nat.totient_pos.mpr (by omega : 0<u)
    have := even_iff_two_dvd.mp (Nat.totient_even h₁)
    omega
  have hφ : (2*(v*k)).totient ≤ 2*d := by
    refine le_trans ?_ ((Nat.totient_super_multiplicative u (v*k)).trans hx)
    rcases Nat.even_or_odd (v*k) with h|h
    · rw [Nat.totient_two_mul_of_even h]
      exact Nat.mul_le_mul_right _ hu'
    rw [Nat.totient_two_mul_of_odd h]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hk : 0<k := by
    by_contra! h
    rw [show k=0 by omega,mul_zero,mul_zero] at he
    omega
  have ht := Nat.le_mul_of_pos_right v hk
  obtain ⟨j,hj⟩ := ho
  rw [hj,add_mul,one_mul,mul_assoc] at he
  refine ⟨2*(v*k),⟨by omega,hφ⟩,⟨even_iff_two_dvd.mpr (dvd_mul_right ..),v,hv,hv',
    dvd_mul_of_dvd_right (dvd_mul_right ..) _⟩,by omega,j+1,?_⟩
  rw [mul_add,mul_one,mul_assoc,mul_assoc,mul_add (v*k) j,mul_one,mul_comm (v*k) j]
  omega

theorem cap_four (hd : 0<d) :
    Affordable d (cap d+1) 4 ↔ ¬(cap d-1).Prime ∨ OddPair (cap d) := by
  rw [←cap_ordinary hd le_rfl (by decide : 4≤6)
      (by have := six_le_cap hd;omega : 2*(cap d-1)+4=2*(cap d+1)),←odd_pair_iff hd]
  have he := even_iff_two_dvd.mp (cap_even hd)
  constructor
  · rintro ⟨t,ha,⟨_,_⟩|⟨_,_,_⟩|⟨_,ho⟩|⟨_,ht,ho⟩⟩
    · omega
    · omega
    · exact .inl ⟨t,ha,ho⟩
    exact .inr ⟨t,ha,ht,ho⟩
  rintro (⟨t,ha,ho⟩|⟨t,ha,ht,ho⟩)
  · exact ⟨t,ha,.inr (.inr (.inl ⟨le_rfl,ho⟩))⟩
  exact ⟨t,ha,.inr (.inr (.inr ⟨rfl,ht,ho⟩))⟩

theorem two_gap (hd : 0<d) :
    LateBudget d (cap d+2) s ∧ ¬Affordable d (cap d+2) s ↔ s=6 ∧ (cap d-1).Prime := by
  rw [late_two hd]
  by_cases he : s=6
  · rw [he,cap_six hd]
    tauto
  tauto

theorem one_gap (hd : 0<d) :
    LateBudget d (cap d+1) s ∧ ¬Affordable d (cap d+1) s ↔
      s=4 ∧ (cap d-1).Prime ∧ ¬OddPair (cap d) := by
  rw [late_one hd]
  by_cases he : s=4
  · rw [he,cap_four hd]
    tauto
  tauto

theorem Five.bounded_last (h : Five) :
    ∃ N : ℕ, ∀ d, 0<d → N≤cap d →
      ∀ m s, 3≤s →
      (m+s=2*(cap d+2) →
        (HasCount FrameCount (cap d+2) m d ∧ ¬Affordable d (cap d+2) s ↔
          s=6 ∧ (cap d-1).Prime)) ∧
      (m+s=2*(cap d+1) →
        (HasCount FrameCount (cap d+1) m d ∧ ¬Affordable d (cap d+1) s ↔
          s=4 ∧ (cap d-1).Prime ∧ ¬OddPair (cap d))) := by
  obtain ⟨N,hN⟩ := h.late_degrees
  refine ⟨N,?_⟩
  intro d hd hn m s hs
  have := six_le_cap hd
  constructor
  · intro hm
    rw [(hN _ m s (by omega) hs hm d (by omega)).1,two_gap hd]
  intro hm
  rw [(hN _ m s (by omega) hs hm d (by omega)).1,one_gap hd]

end Directions.BandGap.Lift.Drop
