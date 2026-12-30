module

public import Addenda.Asymptotics.Steps28Specialize
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Projecting the coefficients of a finite real sum

Only the numerators and denominators of velocities need belong to the fixed
algebra R. Project a later, arbitrary list of coefficients over its fraction
field and clear one denominator. All homogeneous identities over R survive.
The projection can be chosen to keep one specified sum nonzero.
-/

@[expose] public section
noncomputable section

open Finset Module

namespace Directions.BandGap.Escape28.Clock.Steps

open scoped nonZeroDivisors

variable {ι E : Type} [Fintype ι]

def word [AddCommGroup E] (w : ι → E) (m : ι → ℤ) : E := ∑ i, m i • w i

def ratWord [AddCommGroup E] [Module ℚ E] (w : ι → E) : (ι → ℚ) →ₗ[ℚ] E where
  toFun c := ∑ i, c i • w i
  map_add' _ _ := by simp [add_smul,sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum,mul_smul]

def coeff (m : ι → ℤ) : ι → ℚ := fun i => (m i : ℚ)

theorem ratWord_coeff [AddCommGroup E] [Module ℚ E] (w : ι → E) (m : ι → ℤ) :
    ratWord w (coeff m) = word w m := by
  change (∑ i, (m i:ℚ) • w i) = _
  simp only [Int.cast_smul_eq_zsmul,word]

def Small (m : ι → ℤ) (R : ℕ) := ∀ i, (m i).natAbs ≤ R

def InBox [AddCommGroup E] (w : ι → E) (R : ℕ) (z : E) :=
  ∃ m : ι → ℤ, Small m R ∧ word w m = z

theorem project (S : Subalgebra ℚ ℝ) (w : ι → ℝ) (m : ι → ℤ)
    (hm : word w m ≠ 0) :
    ∃ z : ι → S, word z m ≠ 0 ∧ ∀ (a b : S) (p q : ι → ℤ),
      (a:ℝ) * word w p = (b:ℝ) * word w q → a * word z p = b * word z q := by
  let K := FractionRing S
  have hi : Function.Injective (algebraMap S ℝ) := fun _ _ h => Subtype.ext h
  let f : K →+* ℝ := IsFractionRing.lift hi
  let : Algebra K ℝ := f.toAlgebra
  have he (x : S) : algebraMap K ℝ (algebraMap S K x) = (x:ℝ) :=
    IsFractionRing.lift_algebraMap hi x
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K hm
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (S⁰) (fun i => φ (w i))
  change ∀ i, ∃ a : S, algebraMap S K a = (d.val : S) • φ (w i) at hd
  choose z hz using hd
  have hw (p : ι → ℤ) : algebraMap S K (word z p) = d.val • φ (word w p) := by
    simp only [word,map_sum,map_zsmul,hz,smul_sum,smul_comm (d.val:S)]
  refine ⟨z,?_,fun a b p q h => ?_⟩
  · intro h0
    have eq := hw m
    rw [h0,map_zero,hφ,Algebra.smul_def,mul_one] at eq
    exact (IsLocalization.map_units K d).ne_zero eq.symm
  have h₁ : (algebraMap S K a) • word w p = (algebraMap S K b) • word w q := by
    rw [Algebra.smul_def,Algebra.smul_def,he,he,h]
  have h₂ := congrArg φ h₁
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h₂
  apply IsFractionRing.injective S K
  rw [map_mul,map_mul,hw,hw,Algebra.smul_def,Algebra.smul_def]
  linear_combination (algebraMap S K d.val) * h₂

theorem specialize {S : Subalgebra ℚ ℝ} {k : ℕ} (hs : Separates S k)
    (w : ι → ℝ) (m : ι → ℤ) (hm : word w m ≠ 0) (u : S) (hu : u ≠ 0) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E),
      FiniteDimensional ℚ E ∧ finrank ℚ E ≤ k ∧
      ∃ (f : S →ₐ[ℚ] E) (z : ι → E), f u ≠ 0 ∧ word z m ≠ 0 ∧
        ∀ (a b : S) (p q : ι → ℤ),
          (a:ℝ) * word w p = (b:ℝ) * word w q →
          f a * word z p = f b * word z q := by
  obtain ⟨v,hv,H⟩ := project S w m hm
  obtain ⟨E,hE,hA,he,hk,f,hf⟩ := hs _ (mul_ne_zero hu hv)
  rw [map_mul] at hf
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hf
  have eq (p : ι → ℤ) : word (f ∘ v) p = f (word v p) := by
    simp only [word,Function.comp_apply,map_sum,map_zsmul]
  refine ⟨E,hE,hA,he,hk,f,f ∘ v,h₁,by rwa [eq],?_⟩
  intro a b p q h
  rw [eq,eq,← map_mul,← map_mul,H a b p q h]

end Directions.BandGap.Escape28.Clock.Steps
