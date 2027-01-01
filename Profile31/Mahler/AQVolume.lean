/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Mahler.AQIterate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {q x y : ℂ} {H n i : ℕ}

namespace Height

open MeasureGrowth.Alphabet Complex
variable {L : Type*} [Field L] {α x' y' : L} {K k m a : ℕ}

variable [Algebra ℚ L] {σ : Fin m → (L →ₐ[ℚ] ℂ)} {R : ℝ}

open MeasureTheory Metric

private theorem multiplicity {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Finset ι) (V : ι → Set X) (B : Set X)
    (hb : MeasurableSet B) (hb' : μ B ≠ ⊤)
    (hv : ∀ i, MeasurableSet (V i)) (hv' : ∀ i, μ (V i)≠⊤)
    (a : ℕ) (hc : ∀ x∈B, ∃ T ⊆ S, T.card=a ∧ ∀ i∈T, x∈V i) :
    μ.real B*(a:ℝ) ≤ ∑ i∈S, μ.real (V i) := by
  let f := B.indicator (fun _ => (a:ℝ))
  let g := fun i => (V i).indicator (fun _ => (1:ℝ))
  have hf : Integrable f μ := (integrable_indicator_iff hb).mpr (integrableOn_const hb')
  have hg (i : ι) (_ : i∈S) : Integrable (g i) μ :=
    (integrable_indicator_iff (hv i)).mpr (integrableOn_const (hv' i))
  have h : f ≤ fun x => ∑ i∈S, g i x := by
    intro x
    have h₁ (i : ι) : 0≤g i x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hx : x∈B
    · obtain ⟨T,hT,ht,hh⟩ := hc x hx
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hT (fun i _ _ => h₁ i))
      have he (i : ι) (hi : i∈T) : g i x=1 := Set.indicator_of_mem (hh i hi) _
      rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one,ht]
      exact (Set.indicator_of_mem hx _).le
    rw [show f x=0 from Set.indicator_of_notMem hx _]
    exact sum_nonneg fun i _ => h₁ i
  have hu := integral_mono hf (integrable_finsetSum S hg) h
  rw [integral_finsetSum S hg] at hu
  simp only [f,g,integral_indicator_const _ hb,integral_indicator_const _ (hv _),
    smul_eq_mul,mul_one] at hu
  exact hu

private theorem measurable_disc (c : Fin m → ℂ) (t : Fin m → ℝ) (R : ℝ) :
    MeasurableSet (discs c t R) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_closedBall)

private theorem finite_disc (c : Fin m → ℂ) (t : Fin m → ℝ) (R : ℝ) :
    volume (discs c t R) ≠ ⊤ := by
  unfold discs
  rw [volume_pi_pi]
  exact (ENNReal.prod_lt_top (fun _ _ => measure_closedBall_lt_top)).ne

theorem Rich.lower (h : Rich σ α R K a n) (hr : 0<R) :
    ((a:ℝ)*∏ i, ‖step σ α i‖)^n ≤ ((box K α n).card:ℝ) := by
  let t := fun i => ‖step σ α i‖^n
  let B := discs 0 t R
  let V := fun p : L×L => discs (place σ p.1 p.2) (fun _ => 1) R
  have hu := multiplicity volume (pairBox K α n) V B (measurable_disc ..) (finite_disc _ _ _)
    (fun _ => measurable_disc ..) (fun _ => finite_disc _ _ _) ((a^n)^2) (by
      intro z hz
      have hh (i : Fin m) : ‖z i‖≤‖step σ α i‖^n*R := by
        simpa only [mem_closedBall,Pi.zero_apply,dist_zero_right] using
          (Set.mem_pi.mp hz) i (Set.mem_univ i)
      obtain ⟨S,hS,hc,_,hp⟩ := h z hh
      refine ⟨S,hS,hc,fun p hm => ?_⟩
      exact Set.mem_pi.mpr fun i _ => by
        simpa only [mem_closedBall,one_mul,dist_eq_norm] using hp p hm i)
  have he (p : L×L) : volume.real (V p)=reference R^m := by
    simpa [V] using volume_discs hr.le (place σ p.1 p.2) (t:=fun _ => 1) (fun _ => zero_le_one)
  have hs : volume.real B=((∏ i, ‖step σ α i‖)^n)^2*reference R^m := by
    rw [show B=discs 0 t R from rfl,volume_discs hr.le _ (fun _ => pow_nonneg (norm_nonneg _) _)]
    simp only [prod_pow]
  simp only [he,hs,sum_const,nsmul_eq_mul,pairBox,card_product,Nat.cast_mul,Nat.cast_pow] at hu
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (pow_pos (reference_pos hr) m)
  rw [mul_pow]
  convert hu using 1 <;> ring

end Height

end ComplexGap


end Directions.Critical
