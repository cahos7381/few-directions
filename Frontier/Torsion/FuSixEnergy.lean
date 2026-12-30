/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixNorm

/-!
# A support bound for sums of cyclotomic squares
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
namespace Six
open _root_.Directions.Torsion IntermediateField
open scoped ComplexConjugate

variable {m : ℕ} {a b : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}

theorem energy_large (hi : ∀ i∈T,IsIntegral ℤ (X i)) (hn : ∀ i∈T,X i≠0) :
    ∃ σ : ℂ ≃+* ℂ, (T.card:ℝ) ≤ ∑ i∈T, ‖σ (X i)‖^2 := by
  obtain ⟨σ,hσ⟩ := large (IsIntegral.prod X hi) (prod_ne_zero_iff.mpr hn)
  refine ⟨σ,?_⟩
  have hp (i) (h : i∈T) : 0< ‖σ (X i)‖^2 :=
    pow_pos (norm_pos_iff.mpr (map_ne_zero_iff σ σ.injective |>.mpr (hn i h))) 2
  have hl := Real.log_nonneg (one_le_pow₀ (n:=2) hσ)
  rw [map_prod,norm_prod,←prod_pow,Real.log_prod (fun i h => (hp i h).ne')] at hl
  have he := hl.trans (sum_le_sum fun i h => Real.log_le_sub_one_of_pos (hp i h))
  simpa only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sub_nonneg] using he

theorem sq_map (hm : 0<m) (ha : a∈cyc m) (σ : ℂ ≃+* ℂ) :
    σ (a*conj a)=(‖σ a‖^2:ℝ) := by rw [map_mul,map_conj hm ha,mul_conj,normSq_eq_norm_sq]

theorem two_count (hm : 0<m) (hm' : ∀ i∈T,X i∈cyc m) (hi : ∀ i∈T,IsIntegral ℤ (X i))
    (he : ∑ i∈T,X i*conj (X i)=2) : (T.filter fun i => X i≠0).card≤2 := by
  let U := T.filter fun i => X i≠0
  have ht : U⊆T := filter_subset _ _
  have hq : ∑ i∈U,X i*conj (X i)=2 :=
    (sum_filter_of_ne (s:=T) (f:=fun i => X i*conj (X i)) (p:=fun i => X i≠0) (fun i _ hn hx => hn (by rw [hx,zero_mul]))).trans he
  obtain ⟨σ,hσ⟩ := energy_large (fun i h => hi i (ht h)) (fun i h => (mem_filter.mp h).2)
  have hb : ∑ i∈U, ‖σ (X i)‖^2=2 := by
    apply Complex.ofReal_injective
    rw [ofReal_sum,←show σ (2:ℂ)=↑(2:ℝ) by rw [map_ofNat];norm_num,←hq,map_sum]
    exact sum_congr rfl fun i h => (sq_map hm (hm' i (ht h)) σ).symm
  exact_mod_cast hσ.trans_eq hb

theorem two_norm (hm : 0<m) (ha : a∈cyc m) (hb : b∈cyc m)
    (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b) (na : a≠0) (nb : b≠0)
    (he : a*conj a+b*conj b=2) : ‖a‖=1 ∧ ‖b‖=1 := by
  have hq (σ : ℂ ≃+* ℂ) : ‖σ a‖^2+‖σ b‖^2=2 := by
    apply Complex.ofReal_injective
    rw [ofReal_add,←sq_map hm ha,←sq_map hm hb,←map_add,he,map_ofNat]
    norm_num
  have hh := disk (ia.mul ib) (mul_ne_zero na nb) (fun σ => by
    rw [map_mul,norm_mul]
    nlinarith [hq σ,sq_nonneg (‖σ a‖-‖σ b‖)])
  rw [norm_mul] at hh
  have ht : ‖a‖^2+‖b‖^2=2 := hq (RingEquiv.refl ℂ)
  have hd : ‖a‖=‖b‖ := by nlinarith [sq_nonneg (‖a‖-‖b‖)]
  rw [hd] at hh ⊢
  have h : ‖b‖=1 := by nlinarith [norm_nonneg b]
  exact ⟨h,h⟩

end Six
end Fu

end Directions.BandGap.Lift
