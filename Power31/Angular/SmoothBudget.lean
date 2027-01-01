/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SmoothStep
public import Power31.Angular.AngularInterface

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# An angular budget from the two local estimates
-/

variable {a b n m i j t c u v w k l z y C A B N M : ℕ} {f : ℕ → ℝ}
  {p q d e g α β ρ H δ D : ℝ} {R : ℝ → ℝ} {T : Table} {P : Finset ℂ}


open Smooth

theorem SmoothControl.angularBudget (hs : SmoothControl) (hc : CoarseFlat) :
    AngularBudget := by
  intro C q
  let U := 2*(10000*(C:ℝ)+1)*q
  have hU : 0 ≤ U := by unfold U;positivity
  obtain ⟨s⟩ := scheme_exists hs hc (cap_one hU)
  obtain ⟨Y,hY,hgains⟩ := gains (by decide : 4 ≤ 32) (by decide : 4 ≤ 20) (offset_ge s.z)
  obtain ⟨A,hA⟩ := exists_nat_gt (max (Real.exp U) (max (s.size:ℝ) (1/s.δ)))
  have h₁ : Real.exp U ≤ A := (le_max_left ..).trans hA.le
  have h₂ := (le_max_right ..).trans hA.le
  have h₃ : s.size ≤ A := by exact_mod_cast (le_max_left ..).trans h₂
  have h₄ : 1/s.δ ≤ A := (le_max_right ..).trans h₂
  have hA' : 0 < A := by exact_mod_cast (Real.exp_pos U).trans_le h₁
  have hprice := Smooth.budget_nonneg C s.z s.nonneg
  refine ⟨A,Y*(1+Smooth.budget C s.z s.price),hA',by positivity,?_⟩
  intro P T B b d ht hb hB hbase
  have hN : T.N ≤ b := (Nat.le_mul_of_pos_left _ (by positivity : 0 < A*(B+1))).trans hbase
  have hsub := T.typical_sub P U
  have hi := s.improves ht hb hU hA' h₃ h₄ hbase
  obtain ⟨c,hc',hcost⟩ := hgains (d:=d) (T.N_pos.trans_le hN) hsub T.mono
    (joint_nonneg T s.z s.nonneg) hi
  refine ⟨T.typical P U,c,hsub,?_,fun _ hx => ht.rate h₁ hx,hc',?_⟩
  · have hl := ht.loss hb hB hU
    have hh : (q:ℝ)*((range T.M \ T.typical P U).card:ℝ) ≤ T.M := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(10000*(C:ℝ)+1))
      unfold U at hl ⊢
      linarith only [hl]
    exact_mod_cast hh
  have hh := joint_total ht hb hB hN s.nonneg s.z d
  refine hcost.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) hY.le).trans ?_)
  exact le_of_eq (by ring)

end Directions.BandGap.Lift.Polar
