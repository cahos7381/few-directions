/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.ComplexPacking.CGPair
public import Lehmer31.ComplexPacking.CGPacking

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {q x y : ℂ} {H n i : ℕ}

theorem digits_ofReal (H : ℕ) (u : ℝ) (n : ℕ) :
    digits H (u:ℂ) n = (Boundary.Words.digits H u n).image Complex.ofReal := by
  induction n with
  | zero => simp only [digits,Boundary.Words.digits,image_singleton,Complex.ofReal_zero]
  | succ n ih =>
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,y,hy,rfl⟩ := digit_mem.mp hx
      rw [ih] at hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨_,Boundary.Words.digit_mem.mpr ⟨i,hi,z,hz,rfl⟩,by push_cast;rfl⟩
    intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,z,hz,rfl⟩ := Boundary.Words.digit_mem.mp hy
    exact digit_mem.mpr ⟨i,hi,_,ih.symm ▸ mem_image_of_mem Complex.ofReal hz,by push_cast;rfl⟩

theorem mass_ofReal (u : ℝ) : mass (u:ℂ) = MeasureGrowth.mass u := by
  unfold mass MeasureGrowth.mass
  rw [←show algebraMap ℝ ℂ u=(u:ℂ) from rfl,minpoly.algebraMap_eq (algebraMap ℝ ℂ).injective]

private theorem real_bound (u : ℝ) (hi : IsIntegral ℤ (u:ℂ)) (H n : ℕ) :
    ((digits H (u:ℂ) n).card:ℝ) ≤ 2+8*((n:ℝ)*H)^((minpoly ℤ (u:ℂ)).natDegree)*mass (u:ℂ)^n := by
  have hu : IsIntegral ℤ u := (isIntegral_algebraMap_iff (B:=ℂ)).mp hi
  rw [digits_ofReal,card_image_of_injective _ Complex.ofReal_injective,mass_ofReal,
    ← show algebraMap ℝ ℂ u=(u:ℂ) from rfl,minpoly.algebraMap_eq (algebraMap ℝ ℂ).injective]
  have hp := MeasureGrowth.mass_positive hu
  apply (MeasureGrowth.digits_bound_all u hu H n).trans
  linarith [show 0 ≤ ((n:ℝ)*H)^((minpoly ℤ u).natDegree)*MeasureGrowth.mass u^n by positivity]

private theorem complex_bound (hi : IsIntegral ℤ q) (hn : conj q ≠ q) (H n : ℕ) :
    ((digits H q n).card:ℝ) ≤ 2+8*((n:ℝ)*H)^((minpoly ℤ q).natDegree)*mass q^n := by
  have hh := mass_positive hi
  let t := (n:ℝ)*H
  let s := t^((minpoly ℤ q).natDegree-2) * mass q ^ n
  let r := (max 1 ‖q‖)^n
  have hr : 0<r := pow_pos (zero_lt_one.trans_le (le_max_left ..)) _
  have hp : 0≤t := by unfold t;positivity
  have hs : 0≤s := by unfold s;positivity
  have hd : 8*t^2*s=8*((n:ℝ)*H)^(minpoly ℤ q).natDegree * mass q^n := by
    unfold s t
    rw [mul_assoc,←mul_assoc (_^2:ℝ),←pow_add,Nat.add_sub_of_le (degree_two hi hn),mul_assoc]
  rw [←hd]
  apply planar_packing hr hs hp _ (fun _ hx _ hy => diameter_max hi hx hy)
  intro x hx y hy hxy
  have hu := separation_pair hi hn hx hy hxy
  rw [mul_assoc] at hu
  exact hu

/-- Uniform upper bound for finite digit sets at any algebraic integer.
Real parameters use a line packing and nonreal ones use planar area. -/
theorem digits_upper_all (hi : IsIntegral ℤ q) (H n : ℕ) :
    ((digits H q n).card:ℝ) ≤ 2+8*((n:ℝ)*H)^((minpoly ℤ q).natDegree)*mass q^n := by
  by_cases hn : conj q = q
  · have he : (q.re:ℂ) = q := by
      refine Complex.ext rfl ?_
      have hv := congrArg Complex.im hn
      rw [Complex.conj_im] at hv
      rw [Complex.ofReal_im]
      linarith
    exact he ▸ real_bound q.re (he.symm ▸ hi) H n
  exact complex_bound hi hn H n

theorem digits_upper (_hq : 1 < ‖q‖) (hi : IsIntegral ℤ q) (H n : ℕ) :
    ((digits H q n).card:ℝ) ≤ 2+8*((n:ℝ)*H)^((minpoly ℤ q).natDegree)*mass q^n :=
  digits_upper_all hi H n

end ComplexGap


end Directions.Critical
