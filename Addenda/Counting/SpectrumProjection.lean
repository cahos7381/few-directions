module

public import Addenda.Counting.SpectrumData

/-!
# Three columns and an exact Hermitian defect identity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Spectrum

open scoped Classical
open Gauge Scale
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}
variable {f g : ℂ → ℂ} {w : ι → ℂ}

def liftProj (u v w : ι → ℂ) (a b : ℂ) (i : ι) :=
  conj b * w i + proj u v a i

def mass (a b : ℂ) := (normSq a+1)+normSq b

theorem mass_pos (a b : ℂ) : 0 < mass a b :=
  add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (normSq_nonneg _) zero_lt_one)
    (normSq_nonneg _)

theorem Triple.projection (h : Triple S u v w) (a b : ℂ) :
    power S (liftProj u v w a b) = mass a b := by
  have hz : gram S w (proj u v a) = 0 := by
    have he : gram S w (proj u v a) = a*gram S w v + gram S w u := by
      simp only [gram,proj,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [map_add,map_mul,starRingEnd_self_apply]
      ring
    simp [he,h.wu,h.wv]
  unfold liftProj
  rw [power_ortho hz,normSq_conj,h.third,h.toOrtho.proj_power,mul_one]
  exact add_comm ..

theorem identity (a b t c : ℂ) :
    mass a b * (normSq t + normSq (a*t) + normSq c) =
      normSq (conj b * c + (conj a * (a*t) + t)) +
      (normSq a+1)*normSq (c-b*t) := by
  have he : conj a * (a*t) + t = ↑(normSq a+1:ℝ)*t := by
    rw [ofReal_add,ofReal_one,← mul_conj]
    ring
  rw [he,normSq_add,normSq_sub,normSq_mul,normSq_mul,normSq_mul,normSq_mul,
    normSq_ofReal,normSq_conj]
  have hg : (conj b * c * conj (↑(normSq a+1:ℝ) * t)).re =
      (normSq a+1) * (c * conj (b*t)).re := by
    rw [map_mul,map_mul,conj_ofReal,← re_ofReal_mul]
    congr 1
    ring
  rw [hg]
  unfold mass
  ring

theorem along_le (he : along u v a i j) (w : ι → ℂ) (b : ℂ) :
    mass a b * (lengthSq u v i j + normSq (w i - w j)) ≤
      normSq (liftProj u v w a b i - liftProj u v w a b j) +
      mass a b * normSq (height u w b i - height u w b j) := by
  have hp : liftProj u v w a b i - liftProj u v w a b j =
      conj b * (w i-w j) + (conj a * (a*(u i-u j)) + (u i-u j)) := by
    unfold liftProj proj
    unfold along at he
    linear_combination conj a * he
  have hr : height u w b i-height u w b j = w i - w j - b*(u i-u j) := by
    unfold height
    ring
  unfold lengthSq
  rw [hp,hr,show v i-v j = _ from he,identity]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (normSq_nonneg _)) (normSq_nonneg _)) _

theorem row_le (ha : ∀ i∈A, ∀ j∈A, along u v a i j) (hc : A.card ≤ 2)
    (w : ι → ℂ) (b : ℂ) :
    mass a b * energy A u v w ≤ 4*power A (liftProj u v w a b) +
      mass a b * scatter A (height u w b) := by
  have h := sum_le_sum fun i hi => sum_le_sum fun j hj => along_le (ha i hi j hj) w b
  simp only [sum_add_distrib,← mul_sum] at h
  have hs : scatter A (liftProj u v w a b) ≤ 4*power A (liftProj u v w a b) := by
    apply (scatter_le _ _).trans
    apply mul_le_mul_of_nonneg_right _ (power_nonneg ..)
    have : (A.card:ℝ) ≤ 2 := by exact_mod_cast hc
    linarith
  unfold energy bill scatter
  exact h.trans (add_le_add_left hs _)

end Spectrum

end Directions
