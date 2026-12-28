module

public import Directions.Reduction.HarmonicViewDensity

/-!
# Identifying a measure on the circle by comparison on a disk
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace HarmonicView

open MeasureTheory Filter
open scoped Classical Topology
variable {μ ν : Measure ℂ} {v w x y z : ℂ} {r M : ℝ} {n m : ℕ}

def OnRing (μ : Measure ℂ) := ∀ᵐ z ∂μ, ‖z‖=1

theorem OnRing.conjugate (h : OnRing μ) : Bounded μ (fun z => conj z) :=
  ⟨Complex.continuous_conj.measurable,h.mono fun z hz => by simpa using hz.le⟩

theorem coord_inverse : coord * star coord = 1 := by
  ext z
  change (z:ℂ) * conj (z:ℂ) = 1
  rw [mul_conj,normSq_eq_norm_sq,show ‖(z:ℂ)‖=1 by simp [ringSet]]
  simp

theorem poly_reduction (m n : ℕ) : poly (m+1) (n+1) = poly m n := by
  calc
    _ = poly m n * (coord * star coord) := by unfold poly;ring
    _ = _ := by rw [coord_inverse,mul_one]

theorem OnRing.read_pow (h : OnRing μ) (n : ℕ) :
    readout μ (coord^n) = ∫ x, x^n ∂μ := by
  apply integral_congr_ae
  filter_upwards [h] with z hz
  change (select z:ℂ)^n = z^n
  rw [select_value hz]

theorem OnRing.read_conj (h : OnRing μ) (n : ℕ) :
    readout μ ((star coord)^n) = ∫ x, (conj x)^n ∂μ := by
  apply integral_congr_ae
  filter_upwards [h] with z hz
  change (conj (select z:ℂ))^n = (conj z)^n
  rw [select_value hz]

theorem mixed (h : OnRing μ) (k : OnRing ν)
    (he : ∀ n : ℕ, (∫ z : ℂ, (conj z)^n ∂μ) = ∫ z : ℂ, (conj z)^n ∂ν) :
    ∀ m n, readout μ (poly m n) = readout ν (poly m n) := by
  intro m
  induction m with
  | zero =>
    intro n
    rw [poly,pow_zero,one_mul,h.read_conj,k.read_conj,he]
  | succ m ih =>
    intro n
    cases n with
    | zero =>
      rw [poly,pow_zero,mul_one,h.read_pow,k.read_pow]
      have ha := he (m+1)
      simp only [←map_pow,integral_conj] at ha
      exact (starRingEnd ℂ).injective ha
    | succ n => rw [poly_reduction]; exact ih n

theorem OnRing.read_test (h : OnRing μ) {f : ℂ → ℝ} (hf : Continuous f) :
    ∃ g : test, readout μ g = ∫ x, (f x:ℂ) ∂μ ∧ ∀ x : ringSet, g x = f x := by
  refine ⟨⟨fun z => (f z:ℂ), by fun_prop⟩,?_,fun _ => rfl⟩
  apply integral_congr_ae
  filter_upwards [h] with z hz
  exact congrArg (fun x => (f x:ℂ)) (select_value hz)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem ring_identify (h : OnRing μ) (k : OnRing ν) (ha : Agree μ ν 1) :
    μ = ν := by
  have hm (f : ℂ → ℝ) (hf : BandGap.UnitTest f) :
      (∫ z, f z ∂μ) = ∫ z, f z ∂ν := by
    obtain ⟨g,hg,hg'⟩ := h.read_test hf.1
    obtain ⟨l,hl,hl'⟩ := k.read_test hf.1
    have he : g=l := ContinuousMap.ext fun z => (hg' z).trans (hl' z).symm
    rw [integral_complex_ofReal] at hg hl
    apply Complex.ofReal_injective
    rw [←hg,←hl,he,agree_all ha]
  exact le_antisymm (BandGap.tests_dominate fun f hf => (hm f hf).le)
    (BandGap.tests_dominate fun f hf => (hm f hf).ge)

theorem profile_identify (h : OnRing μ) (k : OnRing ν)
    (hm : μ.real Set.univ = ν.real Set.univ)
    (hl : ∀ w : ℂ, ‖w‖<1 → (profile ν (fun z => conj z) w).re ≤
      (profile μ (fun z => conj z) w).re) :
    μ=ν := by
  have he (n : ℕ) : (∫ z : ℂ, (conj z)^n ∂μ) = ∫ z : ℂ, (conj z)^n ∂ν := by
    by_cases hn : n=0
    · simp only [hn,pow_zero,integral_const,hm]
    exact h.conjugate.moments k.conjugate hl (Nat.pos_of_ne_zero hn)
  apply ring_identify h k
  intro m n
  rw [one_mul]
  exact mixed h k he m n

end HarmonicView

end Directions
