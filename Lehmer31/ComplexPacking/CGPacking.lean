/-
Few Directions Project. Apache-2.0.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Lehmer31.ComplexPacking.CGField

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {q x y : ℂ} {H n i : ℕ}

open MeasureTheory Metric

private theorem area {ρ : ℝ} (x : ℂ) (hρ : 0 < ρ) :
    volume.real (ball x ρ) = ρ^2 * volume.real (ball (0:ℂ) 1) := by
  rw [measureReal_def,Measure.addHaar_ball_of_pos volume x hρ,Complex.finrank_real_complex,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

private theorem discs_bound {A : Finset ℂ} {ρ R : ℝ} (hρ : 0<ρ) (hR : 0<R)
    (hsep : ∀ x∈A, ∀ y∈A, x≠y → ρ+ρ ≤ dist x y)
    {a : ℂ} (hc : ∀ x∈A, ρ+dist x a ≤ R) :
    (A.card:ℝ)*ρ^2 ≤ R^2 := by
  let V := fun x : ℂ => ball x ρ
  have hdisj : (A:Set ℂ).PairwiseDisjoint V := by
    intro x hx y hy hne
    rw [Function.onFun,Set.disjoint_left]
    intro z hx' hy'
    exact (hsep x hx y hy hne).not_gt ((dist_triangle_left x y z).trans_lt
      (add_lt_add (mem_ball.mp hx') (mem_ball.mp hy')))
  have hsub : (⋃ x∈A, V x) ⊆ ball a R := by
    intro z hz
    obtain ⟨x,hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hx,hz⟩ := Set.mem_iUnion.mp hz
    exact mem_ball.mpr ((dist_triangle z x a).trans_lt
      ((add_lt_add_left (mem_ball.mp hz) (dist x a)).trans_le (hc x hx)))
  have hv := measureReal_mono (μ:=volume) hsub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne),area a hR] at hv
  have hu : 0 < volume.real (ball (0:ℂ) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  simp only [V,area _ hρ,sum_const,nsmul_eq_mul,←mul_assoc] at hv
  exact le_of_mul_le_mul_right hv hu

theorem planar_packing {A : Finset ℂ} {r s t : ℝ}
    (hr : 0<r) (hs : 0≤s) (ht : 0≤t)
    (h : ∀ x∈A, ∀ y∈A, x≠y → r^2 ≤ ‖x-y‖^2 * s)
    (hd : ∀ x∈A, ∀ y∈A, ‖x-y‖ ≤ t*r) :
    (A.card:ℝ) ≤ 2+8*t^2*s := by
  by_cases hn : 1<A.card
  · have hn' : A.offDiag.Nonempty := by
      obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hn
      exact ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩⟩
    obtain ⟨⟨a,b⟩,hp,hmin⟩ := exists_min_image A.offDiag (fun p => dist p.1 p.2) hn'
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hp
    let δ := dist a b
    have hδ : 0<δ := dist_pos.mpr hne
    have hsep : r^2 ≤ δ^2*s := by rw [show δ=‖a-b‖ from dist_eq_norm ..];exact h a ha b hb hne
    have hv : (A.card:ℝ)*(δ/2)^2 ≤ (δ/2+t*r)^2 := by
      apply discs_bound (half_pos hδ) (by positivity) _ (a:=a)
      · intro x hx
        rw [dist_eq_norm]
        exact add_le_add_right (hd x hx a ha) _
      intro x hx y hy hxy
      rw [add_halves]
      exact hmin (x,y) (mem_offDiag.mpr ⟨hx,hy,hxy⟩)
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (half_pos hδ))
    calc
      _ ≤ _ := hv
      _ ≤ 2*(δ/2)^2+2*(t*r)^2 := by nlinarith [sq_nonneg (δ/2-t*r)]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsep (sq_nonneg t)]
  have hl : (A.card:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hn
  linarith [show 0≤8*t^2*s by positivity]

end ComplexGap


end Directions.Critical
