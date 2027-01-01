/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Mahler.AQUpper
public import Lehmer31.Digits.EGEstimate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {q x y : ℂ} {H n i : ℕ}

namespace Height

open MeasureGrowth.Alphabet Complex
variable {L : Type*} [Field L] {α x' y' : L} {K k m a : ℕ}

/-- Separation that persists after arbitrary lower digit blocks. -/
def Apart (α x y : L) : Prop :=
  ∀ k K : ℕ, ∀ u∈box K α k, ∀ v∈box K α k, u+α^k*x≠v+α^k*y

theorem Apart.ne (h : Apart α x' y') : x'≠y' := by
  simpa using h 0 0 0 (mem_singleton_self _) 0 (mem_singleton_self _)

theorem Apart.shift (h : Apart α x' y') (a : L) : Apart α (a+x') (a+y') := by
  intro k K u hu v hv he
  apply h k K u hu v hv
  linear_combination he

theorem Apart.high (h : Apart α x' y') {u v : L} (hu : u∈box K α m) (hv : v∈box K α m) :
    Apart α (u+α^m*x') (v+α^m*y') := by
  intro k J c hc d hd he
  apply h (k+m) (max J K) _ (box_join (box_mono (le_max_left J K) hc)
    (box_mono (le_max_right J K) hu)) _ (box_join (box_mono (le_max_left J K) hd)
      (box_mono (le_max_right J K) hv))
  rw [pow_add]
  linear_combination he

private theorem box_repr (h : x'∈box K α k) :
    ∃ f : ℤ[X], f.degree < (k:WithBot ℕ) ∧ aeval α f=x' := by
  induction k generalizing x' with
  | zero =>
    rw [box,mem_singleton] at h
    exact ⟨0,by simp,by simp [h]⟩
  | succ k ih =>
    obtain ⟨i,_,y,hy,rfl⟩ := mem_box.mp h
    obtain ⟨f,hf,rfl⟩ := ih hy
    refine ⟨C i+f*X,?_,?_⟩
    · apply (degree_add_le ..).trans_lt
      rw [degree_mul_X,Nat.cast_add,Nat.cast_one]
      exact max_lt (degree_C_le.trans_lt (by positivity))
        (WithBot.add_lt_add_right (by simp) hf)
    rw [map_add,map_mul,aeval_C,aeval_X,algebraMap_int_eq,Int.coe_castRingHom,mul_comm]

theorem leading_dvd (f : ℤ[X]) (hf : aeval q f=0) :
    denom q ∣ f.leadingCoeff.natAbs := by
  obtain ⟨g,hg⟩ := primitive_dvd f hf
  rw [hg,leadingCoeff_mul,Int.natAbs_mul]
  exact dvd_mul_right ..

/-- The first differing digit is too small to be the leading coefficient
of a nontrivial relation. The lower blocks have arbitrary alphabet. -/
theorem digit_apart {i j : ℕ} (hi : i<denom q) (hj : j<denom q) (hne : i≠j) :
    Apart (gen q) (i:ℚ⟮q⟯) (j:ℚ⟮q⟯) := by
  intro k K u hu v hv he
  obtain ⟨f,hf,rfl⟩ := box_repr hu
  obtain ⟨g,hg,rfl⟩ := box_repr hv
  let c := (i:ℤ)-j
  have hc : c≠0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  let P := f-g+C c*X^k
  have hd : P.leadingCoeff = c := by
    have h : (f-g).degree < (C c*X^k).degree := by
      rw [degree_C_mul_X_pow _ hc]
      exact (degree_sub_le ..).trans_lt (max_lt hf hg)
    exact (leadingCoeff_add_of_degree_lt h).trans (leadingCoeff_C_mul_X_pow ..)
  have hp : aeval (gen q) P=0 := by
    unfold P c
    rw [map_add,map_sub,map_mul,map_pow,aeval_C,aeval_X,map_sub,map_natCast,map_natCast]
    linear_combination he
  have hp' : aeval q P=0 := by
    have hh := congrArg (algebraMap ℚ⟮q⟯ ℂ) hp
    rwa [←aeval_algebraMap_apply,gen_map,map_zero] at hh
  have hb := leading_dvd P hp'
  rw [hd] at hb
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hb
  unfold c at hh
  omega

end Height

end ComplexGap


end Directions.Critical
