module

public import Directions.Reduction.Trace27Weak

/-!
# Uniformly diffuse laws in a fixed box have an atomless subsequential limit
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {S : Set (Measure ℝ)} {μ : Measure ℝ} {μs : ℕ → Measure ℝ} {R : ℝ}

def Diffuse (S : Set (Measure ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ μ ∈ S, ∀ x y : ℝ, y - x < δ → μ.real (Ioc x y) ≤ ε

theorem Diffuse.equicont (h : Diffuse S) [∀ j, IsFiniteMeasure (μs j)]
    (hs : ∀ j, μs j ∈ S) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, ∀ x y : ℝ, dist x y < δ →
      dist (lineCDF (μs j) x) (lineCDF (μs j) y) ≤ ε := by
  obtain ⟨δ, hd, hh⟩ := h ε he
  refine ⟨δ, hd, ?_⟩
  intro j x y hxy
  rw [Real.dist_eq, abs_lt] at hxy
  rw [Real.dist_eq]
  rcases le_total x y with h|h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (lineCDF_mono _ h)), ← lineCDF_Ioc h]
    exact hh _ (hs j) _ _ (by linarith [hxy.1])
  · rw [abs_of_nonneg (sub_nonneg.mpr (lineCDF_mono _ h)), ← lineCDF_Ioc h]
    exact hh _ (hs j) _ _ hxy.2

theorem Diffuse.cauchy [∀ j, IsFiniteMeasure (μs j)]
    (h : Diffuse S) (hs : ∀ j, μs j ∈ S)
    (hq : ∀ q : ℚ, ∃ a, Tendsto (fun j => lineCDF (μs j) (q : ℝ)) atTop (𝓝 a)) (x : ℝ) :
    CauchySeq (fun j => lineCDF (μs j) x) := by
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨δ, hd, hh⟩ := h.equicont hs (ε / 4) (by positivity)
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show x < x + δ by linarith)
  have hxq : dist x (q : ℝ) < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq₁)]
    linarith
  obtain ⟨a, ha⟩ := hq q
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq (ε / 2) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hm' := hh m x q hxq
  have hn' := hh n x q hxq
  have he' := hN _ hm _ hn
  exact lt_of_le_of_lt (dist_triangle4 _ (lineCDF (μs m) q) (lineCDF (μs n) q) _)
    (by rw [dist_comm (lineCDF (μs n) q)]; linarith)

theorem Diffuse.limit_cont [∀ j, IsFiniteMeasure (μs j)]
    (h : Diffuse S) (hs : ∀ j, μs j ∈ S)
    {F : ℝ → ℝ} (hf : ∀ x, Tendsto (fun j => lineCDF (μs j) x) atTop (𝓝 (F x))) :
    Continuous F := by
  rw [Metric.continuous_iff]
  intro x ε he
  obtain ⟨δ, hd, hh⟩ := h.equicont hs (ε / 2) (by positivity)
  refine ⟨δ, hd, fun y hy => ?_⟩
  exact lt_of_le_of_lt (le_of_tendsto ((hf y).dist (hf x))
    (Eventually.of_forall fun j => hh j y x hy)) (half_lt_self he)

theorem atomless_of_cdf [IsFiniteMeasure μ] (hc : Continuous (lineCDF μ)) :
    NullSingletonClass μ := by
  constructor
  intro x
  apply (measureReal_eq_zero_iff (by finiteness)).mp
  apply le_antisymm _ measureReal_nonneg
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨δ, hd, hh⟩ := Metric.continuous_iff.mp hc x ε he
  have ht := hh (x-δ/2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hle : x-δ/2 < x := by linarith
  have hs : {x} ⊆ Ioc (x-δ/2) x := singleton_subset_iff.mpr ⟨hle, le_rfl⟩
  rw [zero_add]
  apply le_trans (measureReal_mono hs)
  rw [lineCDF_Ioc hle.le]
  exact le_trans (le_abs_self _) (by rw [← Real.dist_eq, dist_comm]; exact ht.le)

theorem InBox.enlarge (h : InBox μ R) {R' : ℝ} (hr : R ≤ R') : InBox μ R' :=
  Filter.Eventually.mono h fun _ hx => Icc_subset_Icc (neg_le_neg hr) hr hx

theorem WeakCDF.inBox [IsFiniteMeasure μ] (hw : WeakCDF μs μ)
    (hb : ∀ j, InBox (μs j) R) : InBox μ (R + 1) := by
  have hl : lineCDF μ (-(R + 1)) = 0 := tendsto_nhds_unique (hw _) (EventuallyEq.tendsto
    (Eventually.of_forall fun j => lineCDF_below (hb j) (by linarith)))
  have hr : mass μ = lineCDF μ (R + 1) := by
    have h : Tendsto (lineCDF μ) atTop (𝓝 (mass μ)) :=
      (ENNReal.tendsto_toReal (by finiteness)).comp (tendsto_measure_Iic_atTop μ)
    apply tendsto_nhds_unique h
    apply EventuallyEq.tendsto
    filter_upwards [eventually_ge_atTop R] with x hx
    exact tendsto_nhds_unique (hw x) ((hw _).congr' (Eventually.of_forall fun j =>
      (lineCDF_above (hb j) (by linarith : R ≤ R+1)).trans
        (lineCDF_above (hb j) hx).symm))
  have h1 : ∀ᵐ x ∂μ, x ∉ Iic (-(R+1)) := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using
      (measureReal_eq_zero_iff (by finiteness)).mp hl
  have h2 : ∀ᵐ x ∂μ, x ∉ Ioi (R+1) := by
    rw [ae_iff]
    simp only [not_not, ofPred_mem_eq]
    apply (measureReal_eq_zero_iff (by finiteness)).mp
    rw [upper_tail_eq, hr, sub_self]
  filter_upwards [h1, h2] with x hx hy
  exact ⟨(not_le.mp hx).le, not_lt.mp hy⟩


theorem Diffuse.subseq [∀ j, IsFiniteMeasure (μs j)] (h : Diffuse S)
    (hs : ∀ j, μs j ∈ S) (hb : ∀ j, InBox (μs j) R)
    (hm : BddAbove (range (fun j => mass (μs j)))) :
    ∃ (φ : ℕ → ℕ) (μ : Measure ℝ), StrictMono φ ∧ IsFiniteMeasure μ ∧
      NullSingletonClass μ ∧ InBox μ (R+1) ∧ WeakCDF (μs ∘ φ) μ := by
  obtain ⟨φ, hφ, hq⟩ := rational_subseq (μs := μs) (νs := μs) (fun _ => le_rfl) hm
  have hi : ∀ j, IsFiniteMeasure ((μs ∘ φ) j) :=
    fun j => inferInstanceAs (IsFiniteMeasure (μs (φ j)))
  have hs' : ∀ j, (μs ∘ φ) j ∈ S := fun j => hs _
  have hb' : ∀ j, InBox ((μs ∘ φ) j) R := fun j => hb _
  choose F hF using fun x => cauchySeq_tendsto_of_complete (h.cauchy hs' hq x)
  have hc := h.limit_cont hs' hF
  obtain ⟨μ, hμ, he⟩ := realize_limit hb' hF hc
  have ha : NullSingletonClass μ := atomless_of_cdf (by rw [funext he]; exact hc)
  have hw : WeakCDF (μs ∘ φ) μ := fun x => by rw [he]; exact hF x
  exact ⟨φ, μ, hφ, hμ, ha, hw.inBox hb', hw⟩

end Trace
end Directions
