module

public import Directions.Reduction.BandGapLoss

/-!
# First variation of the normalized energy estimate
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P V : Finset ℂ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}
    {t q ε : ℝ} {U : ℂ → ℂ} {d : ℂ}

def mixed (P : Finset ℂ) (G : Finset (ℂ × ℂ)) (m ε : ℝ) (z y : ℂ → ℝ) :=
  2 * m * (∑ p ∈ P, z p * y p) -
    (1-ε) * (∑ e ∈ G, (z e.1-z e.2) * (y e.1-y e.2))

def first (P V : Finset ℂ) (E : ℂ → Finset (ℂ × ℂ)) (M : ℂ → ℝ)
    (ε : ℝ) (Z Y : ℂ → ℂ → ℝ) :=
  ∑ d ∈ V, mixed P (E d) (M d) ε (Z d) (Y d)

theorem sum_quad {α : Type*} (A : Finset α) (x : ℝ)
    {f a b c : α → ℝ} (h : ∀ i ∈ A,
    f i = a i * (x*x) + 2 * b i * x + c i) :
    (∑ i ∈ A, f i) = (∑ i ∈ A, a i) * (x*x) +
      2 * (∑ i ∈ A, b i) * x + ∑ i ∈ A, c i := by
  rw [sum_mul,mul_sum,sum_mul,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl h

theorem loss_expand (P : Finset ℂ) (G : Finset (ℂ × ℂ)) (m ε : ℝ)
    (z y : ℂ → ℝ) (x : ℝ) :
    loss P G m ε (fun p => z p + x * y p) =
      loss P G m ε y * (x*x) + 2 * mixed P G m ε z y * x + loss P G m ε z := by
  have hm : mass P (fun p => z p + x * y p) =
      mass P y * (x*x) + 2 * (∑ p ∈ P, z p * y p) * x + mass P z :=
    sum_quad P x (fun _ _ => by ring)
  have hf : form G (fun p => z p + x * y p) =
      form G y * (x*x) + 2 * (∑ e ∈ G, (z e.1-z e.2) * (y e.1-y e.2)) * x + form G z :=
    sum_quad G x (fun _ _ => by ring)
  unfold loss mixed
  rw [hm,hf]
  ring

theorem variation (h : System P V E M t (2*q) ε) (Z Y : ℂ → ℂ → ℝ) :
    (first P V E M ε Z Y)^2 ≤ total P V E M ε Y * total P V E M ε Z := by
  have hp (x : ℝ) : 0 ≤ total P V E M ε Y * (x*x) +
      2 * first P V E M ε Z Y * x + total P V E M ε Z := by
    have he : total P V E M ε (fun d p => Z d p + x * Y d p) =
        total P V E M ε Y * (x*x) + 2 * first P V E M ε Z Y * x + total P V E M ε Z :=
      sum_quad V x (fun d _ => loss_expand P (E d) (M d) ε (Z d) (Y d) x)
    exact he ▸ total_nonneg h _
  have hd := discrim_le_zero hp
  unfold discrim at hd
  linarith

theorem bounded_test (h : System P V E M t (2*q) ε) (he : ε ≤ 1)
    (Y : ℂ → ℂ → ℝ) (hy : ∀ d ∈ V, ∀ p ∈ P, |Y d p| ≤ 1) :
    total P V E M ε Y ≤ 2 * (∑ d ∈ V, M d) * P.card := by
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun d hd => ?_
  have hm : mass P (Y d) ≤ P.card := by
    have hb : mass P (Y d) ≤ ∑ _p ∈ P, (1:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have hs := (sq_le_sq₀ (abs_nonneg (Y d p)) zero_le_one).mpr (hy d hd p hp)
      simpa only [sq_abs,one_pow] using hs
    simpa using hb
  exact (sub_le_self _ (mul_nonneg (sub_nonneg.mpr he) (form_nonneg ..))).trans
    (mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num) (h.nonneg d hd)))

theorem first_bound (hn : Isotropic P) (h : System P V E M t (2*q) ε) (hu : Supports V U)
    (ht : 0 ≤ t) (hq : q^2 ≤ 1) (he : ε ≤ 1)
    (Y : ℂ → ℂ → ℝ) (hy : ∀ d ∈ V, ∀ p ∈ P, |Y d p| ≤ 1) :
    (first P V E M ε (base U) Y)^2 ≤
      (2 * (∑ d ∈ V, M d) * P.card) * deficit P V M t q ε := by
  refine le_trans (variation h _ _) ?_
  exact mul_le_mul (bounded_test h he Y hy) (total_le hn h hu ht hq he)
    (total_nonneg h _) ((total_nonneg h Y).trans (bounded_test h he Y hy))

end BandGap

end Directions
