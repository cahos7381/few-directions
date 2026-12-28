module

public import Directions.Margin.Sift27Basic

/-!
# Unit colours on the marked set and their real and imaginary energy
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap.Tint

open scoped Classical
open Sift
variable {P A V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
variable {Z : ℂ × ℂ → ℂ} {δ ε B c : ℝ} {d x y : ℂ} {p : ℂ × ℂ}

def shade (A : Finset ℂ) (Z : ℂ × ℂ → ℂ) (d x : ℂ) :=
  if x ∈ A then Z (x,d) else 0

def charge (A : Finset ℂ) (Z : ℂ × ℂ → ℂ) (d : ℂ) (e : ℂ × ℂ) :=
  ‖shade A Z d e.1 - shade A Z d e.2‖^2

def toll (A : Finset ℂ) (Z : ℂ × ℂ → ℂ) (e : ℂ × ℂ) :=
  charge A Z (code (e.1-e.2)) e

def corr (Z : ℂ × ℂ → ℂ) (e : ℂ × ℂ) :=
  (Z (e.1,code (e.1-e.2)) * conj (Z (e.2,code (e.1-e.2)))).re

theorem quad (x : ℂ) : ‖x‖^2 = x.re^2 + x.im^2 := by
  rw [← normSq_eq_norm_sq,normSq_apply]
  ring

theorem cross (x y : ℂ) :
    ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*(x * conj y).re := by
  simp only [quad,sub_re,sub_im,mul_re,conj_re,conj_im]
  ring

theorem sum_charge (A : Finset ℂ) (Z : ℂ × ℂ → ℂ) (d : ℂ) (D : Finset (ℂ × ℂ)) :
    ∑ e ∈ D, charge A Z d e =
      form D (fun x => (shade A Z d x).re) + form D (fun x => (shade A Z d x).im) := by
  simp only [charge,quad,sub_re,sub_im,sum_add_distrib,form]

theorem sum_shade (hs : A ⊆ P) (hu : ∀ w, ‖Z w‖ = 1) (d : ℂ) :
    mass P (fun x => (shade A Z d x).re) + mass P (fun x => (shade A Z d x).im) =
      (A.card : ℝ) := by
  rw [mass,mass,←sum_add_distrib]
  calc
    _ = ∑ x ∈ P, if x ∈ A then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro x _
      rw [← quad]
      by_cases hx : x ∈ A <;> simp [shade,hx,hu]
    _ = _ := by rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]; simp

end BandGap.Tint

end Directions
