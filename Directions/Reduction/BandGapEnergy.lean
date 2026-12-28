module

public import Directions.Reduction.BandGapGeometric

/-!
# Projected energy and the quadratic loss from removing short edges
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P S D W : Finset ℂ} {x y u v z : ℂ} {r s g w : ℝ} {a : ℕ}


variable {t q : ℝ} {G : Finset (ℂ × ℂ)}

/-- Centered empirical measure with covariance the identity. -/
def Isotropic (P : Finset ℂ) :=
  ∀ u : ℂ, ‖u‖ = 1 → (∑ p ∈ P, det u p) = 0 ∧ mass P (det u) = P.card

def lengthSum (G : Finset (ℂ × ℂ)) := ∑ e ∈ G, ‖e.1-e.2‖ ^ 2

def along (u : ℂ) := det (-(I * u))

theorem along_norm (hu : ‖u‖ = 1) : ‖-(I * u)‖ = 1 := by
  rw [norm_neg,norm_mul,norm_I,hu,one_mul]

theorem pythagorean (hu : ‖u‖ = 1) (x y : ℂ) :
    (det u x - det u y)^2 + (along u x - along u y)^2 = ‖x-y‖^2 := by
  unfold along
  rw [← det_diff,← det_diff]
  have h : (det u (x-y))^2 + (det (-(I*u)) (x-y))^2 = normSq u * normSq (x-y) := by
    simp only [det,neg_re,neg_im,I_mul_re,I_mul_im,normSq_apply]
    ring
  rw [h,normSq_eq_norm_sq,normSq_eq_norm_sq,hu,one_pow,one_mul]

theorem projected (hu : ‖u‖ = 1) (hxy : x ≠ y)
    (hd : dist (code u) (code (x-y)) ≤ 2*q) :
    (1 - q^2) * ‖x-y‖^2 ≤ (along u x - along u y)^2 := by
  have ha := height_of_label hu hxy hd
  have hs := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans ha)).mpr ha
  rw [sq_abs,mul_pow] at hs
  linarith [pythagorean hu x y]

theorem full_length (hn : Isotropic P) :
    lengthSum (P ×ˢ P) = 4 * (P.card : ℝ)^2 := by
  have he : lengthSum (P ×ˢ P) =
      form (P ×ˢ P) (det 1) + form (P ×ˢ P) (along 1) := by
    unfold lengthSum form
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => (pythagorean norm_one _ _).symm)
  obtain ⟨h₁,h₂⟩ := hn 1 norm_one
  obtain ⟨h₃,h₄⟩ := hn _ (along_norm norm_one)
  rw [he,complete,complete,along,h₁,h₂,h₃,h₄]
  ring

theorem long_filter (P : Finset ℂ) (ht : 0 ≤ t) :
    long P t = (P ×ˢ P).filter fun e => t < ‖e.1-e.2‖ := by
  ext e
  rw [mem_long,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨hx,hy,_⟩,he⟩
    exact ⟨⟨hx,hy⟩,he⟩
  · rintro ⟨⟨hx,hy⟩,he⟩
    refine ⟨⟨hx,hy,?_⟩,he⟩
    intro h
    rw [h,sub_self,norm_zero] at he
    exact not_lt_of_ge ht he

theorem long_length (hn : Isotropic P) (ht : 0 ≤ t) :
    (4 - t^2) * (P.card : ℝ)^2 ≤ lengthSum (long P t) := by
  have h : lengthSum (P ×ˢ P) ≤ lengthSum (long P t) +
      ∑ _e ∈ P ×ˢ P, t^2 := by
    rw [long_filter _ ht,lengthSum,lengthSum,sum_filter,← sum_add_distrib]
    refine sum_le_sum (fun e _ => ?_)
    split
    · linarith [sq_nonneg t]
    · rename_i he
      exact le_trans ((sq_le_sq₀ (norm_nonneg _) ht).mpr (le_of_not_gt he)) (by simp)
  rw [full_length hn,sum_const,nsmul_eq_mul,card_product,Nat.cast_mul] at h
  linarith

end BandGap

end Directions
