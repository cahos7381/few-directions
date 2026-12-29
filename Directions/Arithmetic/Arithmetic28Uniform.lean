module

public import Directions.Arithmetic.Arithmetic28Cost

/-!
# Uniform near-linear degree upper bound for every size

A square-root interval always contains a multiple of a large factorial.
The choice of a dyadic factorial makes the entire bound elementary and
explicit, including its constants. No geometric limit theorem is needed
for these witnesses.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical

namespace Directions

open Literal Arithmetic

namespace Arithmetic

variable {f h n : ℕ}

theorem totient_ratio_mono (hd : f∣h) (hh : 0<h) :
    h.totient*f ≤ f.totient*h := by
  have hmono : (∏ p∈h.primeFactors, (1-(p:ℚ)⁻¹)) ≤ ∏ p∈f.primeFactors, (1-(p:ℚ)⁻¹) := by
    apply prod_le_prod_of_subset_of_le_one₀ (Nat.primeFactors_mono hd hh.ne')
    · intro p hp
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀
        (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt.le))
    exact fun _ _ _ => sub_le_self _ (by positivity)
  have ht : (h.totient:ℚ)*f ≤ f.totient*h := by
    rw [Nat.totient_eq_mul_prod_factors,Nat.totient_eq_mul_prod_factors]
    rw [mul_right_comm,mul_right_comm (f:ℚ),mul_comm (f:ℚ) (h:ℚ)]
    exact mul_le_mul_of_nonneg_left hmono (by positivity)
  exact_mod_cast ht

/-- A useful rounding step for any positive divisor. -/
theorem nearby_multiple (n : ℕ) (hf : 0<f) :
    ∃ t, f∣t ∧ n≤t ∧ t<n+f := by
  by_cases hd : f∣n
  · exact ⟨n,hd,le_rfl,by omega⟩
  refine ⟨f*(n/f+1),Nat.dvd_mul_right ..,(Nat.lt_mul_div_succ n hf).le,?_⟩
  have hl : f*(n/f)<n := lt_of_le_of_ne (Nat.mul_div_le ..) (fun e => hd ⟨_,e.symm⟩)
  rw [mul_add,mul_one]
  omega

private theorem factorial_bound (j : ℕ) : (2^j).factorial ≤ 2^(2^(2*j)) := by
  apply (Nat.factorial_le_pow _).trans
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

private theorem factorial_lower (j : ℕ) :
    j ≤ Nat.log 2 (Nat.log 2 (2^j).factorial)+1 := by
  cases j with
  | zero => omega
  | succ j =>
    rw [Nat.succ_le_succ_iff]
    apply Nat.le_log_of_pow_le (by decide)
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_succ']
    exact (Nat.le_mul_of_pos_right _ (Nat.factorial_pos (2^j))).trans
      (Nat.two_pow_mul_factorial_le_factorial_two_mul _)

theorem nearby_order (hn : 16≤n) :
    ∃ h, n≤h ∧ (h-n)^2≤n ∧ 4*h≤5*n ∧
      (Nat.log 2 (Nat.log 2 n)+3)*h.totient≤8*h := by
  let L := Nat.log 2 (Nat.log 2 n)
  let j := L/2-1
  let f := (2^j).factorial
  have hl : 2≤L := Nat.le_log_of_pow_le (by decide)
    (Nat.le_log_of_pow_le (by decide) hn)
  have hf : 0<f := Nat.factorial_pos _
  have hf2 : f^2≤n := by
    calc
      _ ≤ (2^(2^(2*j)))^2 := Nat.pow_le_pow_left (factorial_bound j) 2
      _ = 2^(2^(2*j+1)) := by rw [←pow_mul,pow_succ 2 (2*j)]
      _ ≤ 2^(2^L) := Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by decide) (by unfold j;omega))
      _ ≤ 2^Nat.log 2 n := Nat.pow_le_pow_right (by decide)
        (Nat.pow_log_le_self 2 (Nat.log_pos (by decide : 1<2) (by omega : 2≤n)).ne')
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  obtain ⟨h,hd,hh,hh'⟩ := nearby_multiple n hf
  have hs : 4*f≤n := by nlinarith
  refine ⟨h,hh,(Nat.pow_le_pow_left (by omega) 2).trans hf2,by omega,?_⟩
  have hlog : j ≤ Nat.log 2 (Nat.log 2 f)+1 := factorial_lower j
  have hL : L+3≤2*(Nat.log 2 (Nat.log 2 f)+4) := by unfold j at hlog;omega
  have ht : (L+3)*f.totient ≤ 8*f := by
    have hu : (Nat.log 2 (Nat.log 2 f)+4)*f.totient ≤ 4*f := factorial_totient j
    have := Nat.mul_le_mul_right f.totient hL
    nlinarith
  apply Nat.le_of_mul_le_mul_right _ hf
  calc
    _ = (L+3)*(h.totient*f) := by rw [mul_assoc]
    _ ≤ (L+3)*(f.totient*h) := Nat.mul_le_mul_left _ (totient_ratio_mono hd (by omega))
    _ = (L+3)*f.totient*h := by rw [mul_assoc]
    _ ≤ 8*f*h := Nat.mul_le_mul_right _ ht
    _ = _ := by ring

end Arithmetic

/-- The direction excess is at most √n and the field degree is
at most 5n / (floor(log₂ floor(log₂ n)) + 3). -/
theorem jamison_degree_uniform {n : ℕ} (hn : 16≤n) :
    ∃ (K : IntermediateField ℚ ℝ) (_ : FiniteDimensional ℚ K) (P : Finset ℂ),
      P.card=n ∧ (∀ z∈P, PointOver K z) ∧ NoThreeCollinear P ∧ OnEllipse P ∧
      (∀ z∈P, Vertex P z) ∧ ((slopes P).card-n)^2≤n ∧ 4*(slopes P).card≤5*n ∧
      (Nat.log 2 (Nat.log 2 n)+3)*Module.finrank ℚ K ≤ 5*n := by
  obtain ⟨h,hh,hs,hq,ht⟩ := nearby_order hn
  obtain ⟨K,hk,ha,he⟩ := least_trace_field (by omega : 4≤h)
  have hw : Window n h h := .inl ⟨hh,le_rfl⟩
  obtain ⟨m,hm,P,⟨hp,hg,hu,hv,hc⟩,hl⟩ := hw.ellipse ha (by omega) (by omega)
  refine ⟨K,hk,P,hc,hp,no_three_iff.mpr hg,hu,hv,?_⟩
  rw [card_slopes,hl]
  rw [←he,show ∀ a b : ℕ, a*(2*b)=2*(a*b) from fun _ _ => by ring] at ht
  exact ⟨(Nat.pow_le_pow_left (by omega) 2).trans hs,by omega,by omega⟩

end Directions
