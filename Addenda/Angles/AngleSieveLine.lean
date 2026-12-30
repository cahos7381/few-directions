module

public import Addenda.Results.JamisonMeshStep
public import Addenda.Angles.AngleSievePrimitive

/-!
# Integral tangent vectors for mobile angle tables
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
open AngleGrid AngleRay
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
variable {h H T L : ℕ} {c : ℤ} {φ : Form ι}

def spectrum (a : ι) (f : ι → ℝ) : Set ℕ := {N | ∃ z, onGrid a f N z ∧ primitive N z}

def tangent (a : ι) (f : ι → ℝ) (v : ι → ℤ) :=
  v a=0 ∧ ∀ i j k l (t : ℤ), |t|≤2 → f i+f j=f k+f l+t → rise v i j k l=0

def chord (M N : ℕ) (z v : ι → ℤ) := (M:ℤ) • v - (N:ℤ) • z

theorem chord_margin :
    rise (chord M N z v) i j k l =
      (M:ℤ)*slack N v i j k l t-(N:ℤ)*slack M z i j k l t := by
  simp only [chord,slack,rise,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem chord_tangent (hz : onGrid a f M z) (hv : onGrid a f N v) :
    tangent a f (chord M N z v) := by
  refine ⟨by simp [chord,hz.2.1,hv.2.1],?_⟩
  intro i j k l t ht he
  rw [chord_margin (t:=t),sign_eq hz ht he,sign_eq hv ht he]
  ring

theorem chord_ne (hm : 0<M) (hn : 0<N) (hh : fractions M z ≠ fractions N v) :
    chord M N z v≠0 := by
  intro h
  apply hh
  ext i
  have he := congrFun h i
  simp only [chord,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,sub_eq_zero] at he
  rw [fractions,fractions,div_eq_div_iff (by positivity) (by positivity),
    mul_comm (z i:ℝ),mul_comm (v i:ℝ)]
  exact_mod_cast he.symm

theorem tangent.reduce (ht : tangent a f (c • v)) (hc : 0<c) : tangent a f v := by
  have ha := ht.1
  rw [Pi.smul_apply,smul_eq_mul] at ha
  refine ⟨(mul_eq_zero.mp ha).resolve_left hc.ne',?_⟩
  intro i j k l t h he
  have hh : c*rise v i j k l=0 := by
    rw [←ht.2 i j k l t h he]
    simp only [rise,Pi.smul_apply,smul_eq_mul]
    ring
  exact (mul_eq_zero.mp hh).resolve_left hc.ne'

end AngleSieve

end Directions
