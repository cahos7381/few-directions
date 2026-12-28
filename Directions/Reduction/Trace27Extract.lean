module

public import Directions.Reduction.Trace27CDF

/-!
# Submeasure compactness under a varying atomless upper law
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {μ ν : Measure ℝ} {R : ℝ} {μs νs : ℕ → Measure ℝ}

theorem rational_subseq [∀ j, IsFiniteMeasure (νs j)]
    (hh : ∀ j, μs j ≤ νs j) (hm : BddAbove (range (fun j => mass (νs j)))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ q : ℚ, ∃ a, Tendsto (fun j => lineCDF (μs (φ j)) (q : ℝ)) atTop (𝓝 a) := by
  obtain ⟨M, hM⟩ := hm
  let f := fun j (q : ℚ) => lineCDF (μs j) (q : ℝ)
  have hc : IsCompact {g : ℚ → ℝ | ∀ q, g q ∈ Icc 0 M} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hf (j : ℕ) : f j ∈ {g : ℚ → ℝ | ∀ q, g q ∈ Icc 0 M} := by
    intro q
    exact ⟨measureReal_nonneg, (lineCDF_le (hh j) q).trans
      ((lineCDF_bounds _ _).2.trans (hM (mem_range_self j)))⟩
  obtain ⟨g, _, φ, hφ, hg⟩ := hc.tendsto_subseq hf
  exact ⟨φ, hφ, fun q => ⟨g q, tendsto_pi_nhds.mp hg q⟩⟩

/-- Rational cuts control all cuts because the containing law is continuous. -/
theorem lineCDF_cauchy [IsFiniteMeasure ν] [NullSingletonClass ν]
    [∀ j, IsFiniteMeasure (μs j)] [∀ j, IsFiniteMeasure (νs j)]
    (hh : ∀ j, μs j ≤ νs j) (hv : WeakCDF νs ν)
    (hq : ∀ q : ℚ, ∃ a, Tendsto (fun j => lineCDF (μs j) (q : ℝ)) atTop (𝓝 a)) (x : ℝ) :
    CauchySeq (fun j => lineCDF (μs j) x) := by
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨δ, hd, hδ⟩ := Metric.continuous_iff.mp (lineCDF_cont ν) x (ε / 4) (by positivity)
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show x < x + δ by linarith)
  have ht := hδ q (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq₁)]; linarith)
  rw [Real.dist_eq, abs_lt] at ht
  have hd' : ∀ᶠ j in atTop, lineCDF (νs j) q - lineCDF (νs j) x < ε / 3 :=
    ((hv q).sub (hv x)).eventually (eventually_lt_nhds (by linarith [ht.2]))
  obtain ⟨a, ha⟩ := hq q
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hd'.and (Metric.tendsto_nhds.mp ha (ε / 4) (by positivity)))
  refine ⟨N, fun m hm n hn => ?_⟩
  obtain ⟨hm₁, hm₂⟩ := hN m hm
  obtain ⟨hn₁, hn₂⟩ := hN n hn
  rw [Real.dist_eq, abs_lt] at hm₂ hn₂ ⊢
  have em := lineCDF_incr (hh m) hq₁.le
  have en := lineCDF_incr (hh n) hq₁.le
  have lm := lineCDF_mono (μs m) hq₁.le
  have ln := lineCDF_mono (μs n) hq₁.le
  constructor <;> linarith only [he, hm₁, hm₂.1, hm₂.2, hn₁, hn₂.1, hn₂.2, em, en, lm, ln]

theorem lineCDF_limit_cont {F : ℝ → ℝ} [IsFiniteMeasure ν] [NullSingletonClass ν]
    [∀ j, IsFiniteMeasure (μs j)] [∀ j, IsFiniteMeasure (νs j)]
    (hh : ∀ j, μs j ≤ νs j) (hv : WeakCDF νs ν)
    (hF : ∀ x, Tendsto (fun j => lineCDF (μs j) x) atTop (𝓝 (F x))) :
    Continuous F := by
  have hmono : Monotone F := by
    intro x y hxy
    exact le_of_tendsto_of_tendsto (hF x) (hF y)
      (Eventually.of_forall fun j => lineCDF_mono _ hxy)
  have hdom (x y : ℝ) (hxy : x ≤ y) :
      dist (F x) (F y) ≤ dist (lineCDF ν x) (lineCDF ν y) := by
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono hxy)),
      dist_comm (lineCDF ν x), Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (lineCDF_mono ν hxy))]
    exact le_of_tendsto_of_tendsto ((hF y).sub (hF x)) ((hv y).sub (hv x))
      (Eventually.of_forall fun j => lineCDF_incr (hh j) hxy)
  rw [Metric.continuous_iff]
  intro x ε he
  obtain ⟨δ, hd, hδ⟩ := Metric.continuous_iff.mp (lineCDF_cont ν) x ε he
  refine ⟨δ, hd, fun y hy => ?_⟩
  apply lt_of_le_of_lt _ (hδ y hy)
  rcases le_total y x with h|h
  · exact hdom y x h
  · rw [dist_comm, dist_comm (lineCDF ν y)]
    exact hdom x y h


theorem realize_limit {F : ℝ → ℝ} [∀ j, IsFiniteMeasure (μs j)]
    (hb : ∀ j, InBox (μs j) R)
    (hF : ∀ x, Tendsto (fun j => lineCDF (μs j) x) atTop (𝓝 (F x)))
    (hc : Continuous F) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ x, lineCDF μ x = F x := by
  have hn (x : ℝ) : 0 ≤ F x :=
    ge_of_tendsto (hF x) (Eventually.of_forall fun j => (lineCDF_bounds _ _).1)
  have hmono : Monotone F := fun x y hxy => le_of_tendsto_of_tendsto (hF x) (hF y)
    (Eventually.of_forall fun j => lineCDF_mono _ hxy)
  let G : StieltjesFunction ℝ := ⟨F, hmono, fun x => hc.continuousWithinAt⟩
  have hbot : Tendsto G atBot (𝓝 0) := by
    apply EventuallyEq.tendsto
    filter_upwards [eventually_lt_atBot (-R)] with x hx
    exact tendsto_nhds_unique (hF x) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun j => (lineCDF_below (hb j) hx).symm))
  have htop : Tendsto G atTop (𝓝 (F R)) := by
    apply EventuallyEq.tendsto
    filter_upwards [eventually_ge_atTop R] with x hx
    exact tendsto_nhds_unique (hF x) ((hF R).congr' (Eventually.of_forall fun j =>
      (lineCDF_above (hb j) le_rfl).trans (lineCDF_above (hb j) hx).symm))
  refine ⟨G.measure, G.isFiniteMeasure hbot htop, ?_⟩
  intro x
  rw [lineCDF, Measure.real, G.measure_Iic hbot, sub_zero,
    ENNReal.toReal_ofReal (show 0 ≤ G x from hn x)]
  rfl

/-- A split of each varying upper law yields a subsequential split of its limit.
Both marginal distribution functions converge everywhere. -/
theorem subseq_submeasure [IsFiniteMeasure ν] [NullSingletonClass ν]
    [∀ j, IsFiniteMeasure (μs j)] [∀ j, IsFiniteMeasure (νs j)]
    (hh : ∀ j, μs j ≤ νs j) (hv : WeakCDF νs ν)
    (hB : InBox ν R) (hb : ∀ j, InBox (νs j) R) :
    ∃ (φ : ℕ → ℕ) (μ : Measure ℝ), StrictMono φ ∧ μ ≤ ν ∧
       WeakCDF (μs ∘ φ) μ ∧ WeakCDF (fun j => νs (φ j) - μs (φ j)) (ν - μ) := by
  obtain ⟨φ, hφ, hq⟩ := rational_subseq hh (hv.total hB hb).bddAbove_range
  have hh' : ∀ j, (μs ∘ φ) j ≤ (νs ∘ φ) j := fun j => hh _
  have hv' := hv.subseq hφ
  have : ∀ j, IsFiniteMeasure ((μs ∘ φ) j) := fun j => inferInstanceAs (IsFiniteMeasure (μs (φ j)))
  have : ∀ j, IsFiniteMeasure ((νs ∘ φ) j) := fun j => inferInstanceAs (IsFiniteMeasure (νs (φ j)))
  choose F hF using fun x => cauchySeq_tendsto_of_complete (lineCDF_cauchy hh' hv' hq x)
  have hc := lineCDF_limit_cont hh' hv' hF
  obtain ⟨μ, hμ, he⟩ := realize_limit (fun j => (hb _).mono (hh' j)) hF hc
  let βs := fun j => νs (φ j) - μs (φ j)
  have hvβ : ∀ x, Tendsto (fun j => lineCDF (βs j) x) atTop (𝓝 (lineCDF ν x - F x)) := by
    intro x
    apply ((hv' x).sub (hF x)).congr'
    apply Eventually.of_forall
    intro j
    have hs := lineCDF_add (βs j) (μs (φ j)) x
    rw [show βs j + μs (φ j) = νs (φ j) from Measure.sub_add_cancel_of_le (hh _)] at hs
    change lineCDF (νs (φ j)) x - lineCDF (μs (φ j)) x = lineCDF (βs j) x
    exact sub_eq_of_eq_add hs
  obtain ⟨β, hβ, hβe⟩ := realize_limit (μs := βs)
    (fun j => (hb _).mono Measure.sub_le) hvβ ((lineCDF_cont ν).sub hc)
  have hsplit : β + μ = ν := by
    apply ext_lineCDF
    intro x
    rw [lineCDF_add, hβe, he, sub_add_cancel]
  have hres : ν - μ = β := by rw [← hsplit, Measure.add_sub_cancel]
  refine ⟨φ, μ, hφ, ?_, ?_, ?_⟩
  · rw [← hsplit]
    exact Measure.le_add_left le_rfl
  · intro x
    rw [he]
    exact hF x
  · intro x
    rw [hres, hβe]
    exact hvβ x

end Trace
end Directions
