module

public import Addenda.Asymptotics.SlopeCopyTransport

/-!
# Retaining the sign of the slope chart across the transfer
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Copy

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid
open Real (pi)
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ} {a b d r : ℝ}
    {n m i j k l N : ℕ} {F L : PlaneMap} {ι : Type}
    {f h : ι → ℝ} {p q e : ι → ℂ}


variable {U V : ℂ → ℂ}

theorem Match.signed (o : Match A U V) (hs : s∈A*A) (ht : t∈A*A) (hu : u∈A*A)
    (hts : t≠s) (hus : u≠s) (d : ℝ) :
    d*height s t<d*height s u ↔ d*height (V s) (V t)<d*height (V s) (V u) := by
  rcases lt_trichotomy 0 d with h|h|h
  · rw [mul_lt_mul_iff_right₀ h,mul_lt_mul_iff_right₀ h]
    exact o.triple s hs t ht u hu hts hus
  · simp [←h]
  have h' := (mul_lt_mul_iff_right₀ (show 0< -d by linarith)).trans
    ((o.triple s hs u hu t ht hus hts).trans
      (mul_lt_mul_iff_right₀ (show 0< -d by linarith)).symm)
  simpa only [neg_mul,neg_lt_neg_iff] using h'

theorem oriented_cut (hu : UnitSet A) (hs : s∈products A) (ht : t∈products A)
    (hne : s≠t) (hd : d≠0)
    (hh : ∀ z∈products A,z≠s → z≠t → d*height s t<d*height s z) :
    ∃ (w : ℂ) (b : ℝ) (F : PlaneMap), Cut A s t w d b F := by
  let w := cexp (Complex.log s⁻¹/2)
  have hw : w^2=s⁻¹ := by
    rw [pow_two,show w=cexp (Complex.log s⁻¹/2) from rfl,←exp_add,add_halves,
      exp_log (inv_ne_zero (unit_ne (prod_unit hu _ hs)))]
  have h₁ : ‖w‖=1 := by
    have he := congrArg norm hw
    rw [norm_pow,norm_inv,prod_unit hu _ hs,inv_one] at he
    nlinarith [norm_nonneg w]
  obtain ⟨x,hx,hmax⟩ := (products A).exists_max_image (fun z => d*height s z) ⟨_,ht⟩
  let b := d*height s x+1
  let H := changeAxes b (-d) 1 0 0 0 (by simpa using hd)
  let F := (multiplyBy _ (unit_ne h₁)).trans H
  refine ⟨w,b,F,hu,hs,ht,hne,hd,hh,fun z hz => ?_,h₁,hw,?_,?_⟩
  · exact (hmax z hz).trans_lt (lt_add_one _)
  · intro z;simp [F,H,sub_eq_add_neg]
  intro z;simp [F,H]

theorem Match.cut (o : Match A U V) (hu : UnitSet A) (hv : UnitSet (A.image U))
    (hs : s∈products A) (ht : t∈products A) (hne : s≠t) (hd : d≠0)
    (hh : ∀ z∈products A,z≠s → z≠t → d*height s t<d*height s z) :
    ∃ (w : ℂ) (b : ℝ) (F : PlaneMap), Cut (A.image U) (V s) (V t) w d b F := by
  have hs' : V s∈products (A.image U) := by rw [←o.image_eq hu hv];exact mem_image_of_mem V hs
  have ht' : V t∈products (A.image U) := by rw [←o.image_eq hu hv];exact mem_image_of_mem V ht
  apply oriented_cut hv hs' ht' (fun he => hne
    (o.labels (to_full hu hs) (to_full hu ht) he)) hd
  intro x hx hxs hxt
  rw [←o.image_eq hu hv] at hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have hzs := ne_of_apply_ne V hxs
  exact (o.signed (to_full hu hs) (to_full hu ht) (to_full hu hz) hne.symm hzs d).mp
    (hh _ hz hzs (ne_of_apply_ne V hxt))

end Turn.Copy

end Directions
