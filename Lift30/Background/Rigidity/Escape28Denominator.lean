module

public import Lift30.Background.Rigidity.Escape28Clock
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Quantitative arithmetic obstruction for an integer clock

An arbitrary long full-rank interpolation frame forces the height of the
horizontal coordinate to be smaller than any prescribed power of the slope
bound.  The same bound applies to differences for repeated coordinates.
-/

@[expose] public section
noncomputable section

open Finset Module

namespace Directions.BandGap.Escape28.Clock

variable {ι : Type*} {a b : ι → ℚ} {x u v : ℚ} {d : ℕ}

def size (x : ℚ) : ℕ := max x.den x.num.natAbs

def Lift (f : (ι → ℤ) → ℚ) : Prop :=
  ∃ k C : ℕ, 0 < k ∧ ∀ n : ι → ℤ, ∀ R : ℕ, (∀ i, (n i).natAbs ≤ R) →
    ∃ y : ℤ, (k:ℚ)*f n = y ∧ y.natAbs ≤ C*R

theorem Lift.add {f g : (ι → ℤ) → ℚ} (hf : Lift f) (hg : Lift g) :
    Lift fun n => f n+g n := by
  obtain ⟨k,C,hk,h⟩ := hf
  obtain ⟨l,D,hl,h'⟩ := hg
  refine ⟨k*l,l*C+k*D,by positivity,fun n R hn => ?_⟩
  obtain ⟨p,hp,hu⟩ := h n R hn
  obtain ⟨q,hq,hv⟩ := h' n R hn
  refine ⟨l*p+k*q,?_,?_⟩
  · push_cast
    rw [← hp,← hq]
    ring
  apply (Int.natAbs_add_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,add_mul,mul_assoc,
    mul_assoc k D]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ hv)

theorem Lift.term (i : ι) (a : ℚ) : Lift fun n => (n i:ℚ)*a := by
  refine ⟨a.den,a.num.natAbs,a.den_pos,fun n R hn => ⟨a.num*n i,?_,?_⟩⟩
  · dsimp only
    rw [Int.cast_mul,mul_comm (n i:ℚ) a,← mul_assoc,Rat.den_mul_eq_num]
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (hn i)

theorem Lift.total (s : Finset ι) (a : ι → ℚ) : Lift fun n => ∑ i ∈ s, (n i:ℚ)*a i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,0,by decide,fun _ _ _ => ⟨0,by simp,by simp⟩⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (Lift.term i (a i)).add ih

theorem Lift.coordinates [Fintype ι] (φ : Dual ℚ (ι → ℚ)) (a : ι → ℚ) :
    Lift fun n => φ (fun i => a i*(n i:ℚ)) := by
  classical
  have he (n : ι → ℤ) : (fun i => a i*(n i:ℚ)) =
      ∑ i, (n i:ℚ) • (Pi.single i (a i) : ι → ℚ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_comm]
  simp_rw [he,map_sum,map_smul,smul_eq_mul]
  exact Lift.total ..

theorem size_ratio {A B : ℤ} (hb : B ≠ 0) (h : x = (A:ℚ)/B) :
    size x ≤ max B.natAbs A.natAbs := by
  rw [h,Rat.intCast_div_eq_divInt,size]
  apply max_le_max
  · have hd := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd A B)
    rw [Int.natAbs_natCast] at hd
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hd
  by_cases ha : A = 0
  · simp [ha]
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd A hb))

theorem size_power (x : ℚ) (n : ℕ) : size (x^n) = size x ^ n := by
  rw [size,size,Rat.den_pow,Rat.num_pow,Int.natAbs_pow]
  rcases le_total x.den x.num.natAbs with h|h
  · rw [max_eq_right h,max_eq_right (Nat.pow_le_pow_left h n)]
  rw [max_eq_left h,max_eq_left (Nat.pow_le_pow_left h n)]

theorem Lift.ratio {f g : (ι → ℤ) → ℚ} (hf : Lift f) (hg : Lift g) :
    ∃ A : ℕ, ∀ n : ι → ℤ, ∀ R : ℕ, (∀ i, (n i).natAbs ≤ R) →
      f n ≠ 0 → size (g n/f n) ≤ A*R := by
  obtain ⟨k,C,hk,h⟩ := hf
  obtain ⟨l,D,hl,h'⟩ := hg
  refine ⟨max (l*C) (k*D),fun n R hn hne => ?_⟩
  obtain ⟨p,hp,hu⟩ := h n R hn
  obtain ⟨q,hq,hv⟩ := h' n R hn
  have hp' : (p:ℚ) ≠ 0 := hp ▸ mul_ne_zero (by positivity) hne
  have hh : p ≠ 0 := Int.cast_ne_zero.mp hp'
  apply le_trans (size_ratio (A := k*q) (B := l*p) (by positivity) _)
  · rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    apply max_le
    · exact (Nat.mul_le_mul_left l hu).trans (by rw [← mul_assoc]; gcongr; exact le_max_left ..)
    exact (Nat.mul_le_mul_left k hv).trans (by rw [← mul_assoc]; gcongr; exact le_max_right ..)
  push_cast
  rw [← hp,← hq,div_eq_div_iff hne (by positivity)]
  ring

theorem Regular.size_bound [Fintype ι] (hr : Regular a b (d+1)) :
    ∃ C : ℕ, ∀ (n : ι → ℤ) (x u v : ℚ) (R : ℕ),
      System a b (fun i => n i) x u v → u ≠ 0 ∨ v ≠ 0 →
      (∀ i, (n i).natAbs ≤ R) → size x^(d+1) ≤ C*R := by
  classical
  obtain ⟨T,ht⟩ := hr.certificate
  let f := fun (φ : Dual ℚ (ι → ℚ)) (n : ι → ℤ) => φ (fun i => n i)
  let g := fun (φ : Dual ℚ (ι → ℚ)) (n : ι → ℤ) => φ (fun i => a i^(d+1)*(n i:ℚ))
  have hf (φ : Dual ℚ (ι → ℚ)) : Lift (f φ) := by
    simpa [f] using Lift.coordinates φ (fun _ => 1)
  have hg (φ : Dual ℚ (ι → ℚ)) : Lift (g φ) := Lift.coordinates φ _
  choose A hA using fun φ => (hf φ).ratio (hg φ)
  refine ⟨T.sup A,fun n x u v R hn hu hb => ?_⟩
  obtain ⟨φ,hφ,he,hp⟩ := ht _ _ _ _ hn hu
  have hh : g φ n/f φ n = x^(d+1) := by
    unfold g f
    rw [hp _ le_rfl,mul_div_cancel_left₀ _ he]
  rw [← size_power,← hh]
  exact (hA φ n R hb he).trans (Nat.mul_le_mul_right R (Finset.le_sup hφ))

end Directions.BandGap.Escape28.Clock
