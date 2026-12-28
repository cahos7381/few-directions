module

public import Directions.Reduction.HermiteSum

/-!
# The same circulation in vertex and direction coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Hermite

open scoped Classical
open Wiring Jet Polynomial Vista
variable {P S A : Finset ℂ} {x y z p q a b : ℂ} {t u d h r : ℝ}
  {n m k i j : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]} {Q R : ℝ[X][X]}

def flux (P : Finset ℂ) (Q : ℝ[X][X]) (t : ℝ) (x : ℂ) :=
  ((Jet.weight P x).eval t * (prime Q x).eval t) /
    (derivative (packet (slopeSet P))).eval t

theorem derivative_packet (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P)
    (hne : x ≠ y) (ht : slope x y = t) :
    (derivative (packet (slopeSet P))).eval t =
       (Jet.weight P x).eval t * edgeScale P x y := by
  subst t
  rw [← fundamental hp hx,peel hy hne,track_sub (hp.re_ne hx hy hne)]
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,eval_add,eval_mul,
    eval_sub,eval_X,eval_C,eval_zero,eval_one,edgeScale]
  ring

theorem flux_eq (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P)
    (hne : x ≠ y) (ht : slope x y = t) (Q : ℝ[X][X]) :
    flux P Q t x = flow P Q x y := by
  have hw : (Jet.weight P x).eval t ≠ 0 := fun h =>
    (mem_sdiff.mp ((weight_root hp hx t).mp h)).2 (ht ▸ ray_mem hy hne)
  rw [flux,derivative_packet hp hx hy hne ht,mul_div_mul_left _ _ hw,flow,ht]

theorem flux_vacant (hp : Regular P) (hx : x ∈ vacancy P t) (Q : ℝ[X][X]) :
    flux P Q t x = 0 := by
  obtain ⟨hx,hm⟩ := mem_filter.mp hx
  rw [flux,(weight_root hp hx _).mpr hm,zero_mul,zero_div]

theorem flux_row (hp : Regular P) (hx : x ∈ P) (Q : ℝ[X][X]) :
    ∑ t ∈ slopeSet P, flux P Q t x = ∑ y ∈ P.erase x, flow P Q x y := by
  rw [← sum_subset (seen_sub hx) (fun _ ht he =>
    flux_vacant hp (mem_filter.mpr ⟨hx,mem_sdiff.mpr ⟨ht,he⟩⟩) Q),seen,sum_image
    (slope_injective hp hx)]
  apply sum_congr rfl
  intro y hy
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  exact flux_eq hp hx hy hne.symm rfl _

theorem flux_column (hp : Regular P) (hq : Table P Q)
    (hs : 2*(lines P).card+3 < 3*P.card) (ht : t ∈ slopeSet P) :
    ∑ x ∈ P, flux P Q t x = 0 ∧
    ∑ x ∈ P, x.re * flux P Q t x = 0 ∧
    ∑ x ∈ P, x.im * flux P Q t x = 0 := by
  have he (a b : ℂ) (h : level t a = level t b) :
      (prime Q a).eval t = (prime Q b).eval t := by rw [prime_value,prime_value,h]
  have h₀ := cancel (W:=fun x => (prime Q x).eval t) hp ht (fun _ _ _ _ h => he _ _ h)
  have h₁ := x_cancel hp hq hs ht
  have h₂ := cancel (W:=fun x => level t x * (prime Q x).eval t) hp ht
      (fun _ _ _ _ h => congrArg₂ (· * ·) h (he _ _ h))
  have h₃ : ∑ x ∈ P, x.im * ((Jet.weight P x).eval t * (prime Q x).eval t) = 0 := by
    rw [← sub_eq_zero.mpr (show (0:ℝ) = 0 from rfl)]
    conv_rhs => lhs; rw [← mul_zero t,← h₁]
    conv_rhs => rhs; rw [← h₂]
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rw [level,track,eval_sub,eval_mul,eval_C,eval_C,eval_X]
    ring
  unfold flux
  simp only [← mul_div_assoc,← Finset.sum_div,h₀,h₁,h₃,zero_div,true_and]

end Hermite

end Directions
