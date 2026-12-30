/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.TailMaximal

/-!
# A weak type estimate uniform in the radius
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {E : Window → Set Ω}

theorem integrable_hits (h : ∀ w, MeasurableSet (E w)) (S : Finset Window) :
    Integrable (fun ω => (hits E S ω : ℝ)) μ := by
  simp_rw [hits_eq]
  exact integrable_finsetSum _ fun w _ => (integrable_const 1).indicator (h w)

theorem Stationary.expectation (h : Stationary μ E) (S : Finset Window) :
    ∫ ω, (hits E S ω : ℝ) ∂μ = S.card * μ.real (E 0) := by
  simp_rw [hits_eq]
  rw [integral_finsetSum (f:=fun w => (E w).indicator (1 : Ω → ℝ)) S (fun w _ => (integrable_const 1).indicator (h.sets w))]
  simp only [integral_indicator_one (h.sets _), h.eq, sum_const, nsmul_eq_mul]

theorem Stationary.finite_bound (h : Stationary μ E) (q R : ℕ) :
    μ.real (Tail.high E q R 0) ≤ 16*q*μ.real (E 0) := by
  have hh := h.high q R
  have he : ∫ ω, (hits (Tail.high E q R) (box R) ω : ℝ) ∂μ ≤
      ∫ ω, (4*q:ℝ)*hits E (box (2*R)) ω ∂μ := by
    apply integral_mono (integrable_hits hh.sets _)
      ((integrable_hits h.sets _).const_mul _)
    intro ω
    change (hits (Tail.high E q R) (box R) ω : ℝ) ≤ (4*q:ℝ)*hits E (box (2*R)) ω
    exact_mod_cast high_finite E q R ω
  rw [hh.expectation,integral_const_mul,h.expectation,size_box,size_box] at he
  push_cast at he
  have hc : (2*(2*R)+1:ℝ)^2 ≤ 4*(2*R+1:ℝ)^2 := by exact_mod_cast size_double R
  apply le_of_mul_le_mul_left _ (show 0 < (2*R+1:ℝ)^2 by positivity)
  apply he.trans
  calc
    _ ≤ 4*q*(4*(2*R+1:ℝ)^2*μ.real (E 0)) := by gcongr
    _ = _ := by ring

def maximal (E : Window → Set Ω) (q : ℕ) : Set Ω := ⋃ R : ℕ, Tail.high E q R 0

theorem Stationary.maximal_bound (h : Stationary μ E) (q : ℕ) :
    μ.real (maximal E q) ≤ 16*q*μ.real (E 0) := by
  have hm : Monotone (fun R : ℕ => Tail.high E q R 0) := by
    intro i j hij ω hw
    obtain ⟨s,hs,hh⟩ := hw
    exact ⟨s,hs.trans hij,hh⟩
  have ht := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop (μ:=μ) hm)
  exact le_of_tendsto ht (Eventually.of_forall (h.finite_bound q))

omit [MeasurableSpace Ω] in
theorem outside_maximal {ω : Ω} {q : ℕ} (h : ω ∉ maximal E q) (r : ℕ) :
    q*hits E (box r) ω < (2*r+1)^2 := by
  by_contra! he
  apply h
  refine Set.mem_iUnion.mpr ⟨r,r,le_rfl,?_⟩
  simpa [square] using he

end Directions.BandGap.Lift.Tail
