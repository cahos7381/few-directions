module

public import Directions.Rigidity.JamisonSquareFlux
public import Directions.Rigidity.JamisonMixedGrid
public import Directions.Rigidity.JamisonGridEuler

/-!
# Exact averaging over all lattice offsets in one dimension
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wolff.Lattice

open Filter MeasureTheory
open scoped Classical Topology
variable {n i j : ℕ} {M C B R a b h t x y : ℝ} {u f g : ℂ → ℝ} {z : ℂ}


theorem strip_sum {F : ℝ → ℝ} (hf : Continuous F) (n : ℕ) (a h : ℝ) :
    (∫ x in a..a+n*h, F x) =
      ∫ x in a..a+h, ∑ i ∈ range n, F (x+i*h) := by
  let A (i : ℕ) := a + i*h
  have hh : ∀ i < n, IntervalIntegrable F volume (A i) (A (i+1)) :=
    fun _ _ => hf.intervalIntegrable _ _
  have hi (i : ℕ) (_ : i ∈ range n) :
      IntervalIntegrable (fun x => F (x+i*h)) volume a (a+h) :=
    (hf.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hi]
  have h₀ : A 0 = a := by simp [A]
  rw [show (∫ x in a..a+n*h, F x) = ∫ x in A 0..A n, F x by rw [h₀],
    ← intervalIntegral.sum_integral_adjacent_intervals hh]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_comp_add_right]
  have hx : A (i+1) = a+h+i*h := by unfold A;push_cast;ring
  rw [hx]

theorem square_iterated (hf : Continuous f) (hR : 0 < R) :
    (∫ z in Q R, f z) = ∫ x in (-R)..R, ∫ y in (-R)..R, f ⟨x,y⟩ := by
  have hc : Continuous (fun p : ℝ × ℝ => f ⟨p.1,p.2⟩) :=
    hf.comp equivRealProdCLM.symm.continuous
  have hr : -R ≤ R := by linarith
  rw [square_real_integral,Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod _ (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
  simp only [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hr]

theorem iterated_cont {G : ℝ → ℝ → ℝ} (hg : Continuous (Function.uncurry G)) (a b : ℝ) :
    Continuous (fun x => ∫ y in a..b, G x y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg a b

end Wolff.Lattice

end Directions
