module

public import Lift30.Flows.LawSample
public import Lift30.Thresholds.WindowMoments
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.UrysohnsLemma

/-! # Spatial compactness and support occupancy from empirical laws -/

@[expose] public section
noncomputable section
namespace Lift30

open Filter Topology Finset MeasureTheory
open Directions.BandGap.Lift.Average

variable {I J : Type*} {D : PairCloud I J}

/-- The same rows viewed on a subsequence, keeping the actual labels. -/
def PairCloud.reindex (D : PairCloud I J) (φ : ℕ → ℕ) : PairCloud I J where
  radius := D.radius ∘ φ
  pt := D.pt ∘ φ
  t := D.t ∘ φ
  c := D.c ∘ φ
  E := D.E
  window := D.window ∘ φ
  pos := fun n => D.pos (φ n)
  complete := D.complete
  reverse := D.reverse
  matching := D.matching
  signal := fun n => D.signal (φ n)

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The finite observed windows lift to a fixed compact metric space.
The scale is the limiting number of particles per unit radius. -/
structure WindowEncoding (D : PairCloud I J) (X : Type*) [TopologicalSpace X] where
  mark : ℕ → I → X
  read : C(X,MacroPoint)
  agrees : ∀ n i, i ∈ D.window n → read (mark n i) = D.pt n i
  nonempty : ∀ n, (D.window n).Nonempty
  scale : ℝ
  positive : 0 < scale
  size : Tendsto (fun n => ((D.window n).card:ℝ)/D.radius n) atTop (𝓝 scale)

namespace WindowEncoding

variable (A : WindowEncoding D X)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
def reindex (φ : ℕ → ℕ) (hφ : StrictMono φ) : WindowEncoding (D.reindex φ) X where
  mark := A.mark ∘ φ
  read := A.read
  agrees := fun n => A.agrees (φ n)
  nonempty := fun n => A.nonempty (φ n)
  scale := A.scale
  positive := A.positive
  size := A.size.comp hφ.tendsto_atTop

def law (n : ℕ) : ProbabilityMeasure X :=
  sample (D.window n) (A.nonempty n) (A.mark n)

theorem convergent_subseq :
    ∃ μ : ProbabilityMeasure X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (A.law ∘ φ) atTop (𝓝 μ) :=
  by
    let : FirstCountableTopology (ProbabilityMeasure X) :=
      (moments_embedding (K:=X)).isEmbedding.firstCountableTopology
    exact CompactSpace.tendsto_subseq A.law

variable {μ : ProbabilityMeasure X}

theorem limit (hw : Tendsto A.law atTop (𝓝 μ))
    (f : MacroPoint → ℝ) (hf : Continuous f) :
    Tendsto (fun n => D.empirical n f) atTop
      (𝓝 (A.scale * ∫ x, f (A.read x) ∂(μ : Measure X))) := by
  let g : C(X,ℝ) := ⟨f ∘ A.read,hf.comp A.read.continuous⟩
  have h := A.size.mul ((ProbabilityMeasure.continuous_integral_of_compactSpace g).continuousAt.tendsto.comp hw)
  apply h.congr'
  filter_upwards with n
  change ((D.window n).card:ℝ)/D.radius n * (∫ x, g x ∂(A.law n : Measure X)) =
    D.empirical n f
  rw [law,integral_sample,PairCloud.empirical]
  have he : (∑ i ∈ D.window n, g (A.mark n i)) = ∑ i ∈ D.window n, f (D.pt n i) := by
    apply sum_congr rfl
    intro i hi
    exact congrArg f (A.agrees n i hi)
  rw [he]
  have hn : 0 < ((D.window n).card:ℝ) := Nat.cast_pos.mpr (A.nonempty n).card_pos
  field_simp

theorem moments (hw : Tendsto A.law atTop (𝓝 μ)) : D.MomentData := by
  refine ⟨⟨Set.range A.read,isCompact_range A.read.continuous,
    fun n i hi => ⟨A.mark n i,A.agrees n i hi⟩⟩,?_,fun f hf => ⟨_,A.limit hw f hf⟩⟩
  obtain ⟨C,hC⟩ := A.size.bddAbove_range
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro n
  apply (div_le_iff₀ (D.pos n)).mp
  exact le_trans (hC (Set.mem_range_self n)) (le_max_left _ _)

def support (μ : ProbabilityMeasure X) : Set MacroPoint := A.read '' (μ : Measure X).support

omit [BorelSpace X] in
theorem compact_support (μ : ProbabilityMeasure X) : IsCompact (A.support μ) :=
  Measure.isClosed_support.isCompact.image A.read.continuous

theorem inside (hw : Tendsto A.law atTop (𝓝 μ)) : D.InsideMass (A.support μ) := by
  classical
  rintro _ ⟨x,hx,rfl⟩ U hU
  obtain ⟨V,hVU,hV,hxV⟩ := mem_nhds_iff.mp hU
  obtain ⟨f,hzero,hone,hf⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl
    (isClosed_singleton (x:=A.read x)) (by simpa using hxV)
  let g := fun z => f (A.read z)
  have hgc : Continuous g := f.continuous.comp A.read.continuous
  have hg : 0 < ∫ z, g z ∂(μ : Measure X) := by
    apply (integral_pos_iff_support_of_nonneg (fun z => (hf (A.read z)).1)
      (hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
    apply (Measure.mem_support_iff_forall x).mp hx
    have he : g x = 1 := hone (Set.mem_singleton _)
    exact hgc.continuousAt.eventually_ne (by rw [he]; norm_num : g x ≠ 0)
  have hpos := mul_pos A.positive hg
  refine ⟨_,half_pos hpos,?_⟩
  filter_upwards [(A.limit hw f f.continuous).eventually_const_lt (half_lt_self hpos)]
    with n hn
  let B := (D.window n).filter (fun i => D.pt n i ∈ V)
  refine ⟨B,filter_subset _ _,?_,fun i hi => hVU (mem_filter.mp hi).2⟩
  have he : (∑ i ∈ B, f (D.pt n i)) = ∑ i ∈ D.window n, f (D.pt n i) := by
    apply sum_subset (filter_subset _ _)
    intro i hi hno
    exact hzero (show D.pt n i ∈ Vᶜ from fun h => hno (mem_filter.mpr ⟨hi,h⟩))
  have hs := sum_le_card_nsmul B (fun i => f (D.pt n i)) 1 (fun i _ => (hf _).2)
  rw [he,nsmul_eq_mul,mul_one] at hs
  exact (le_div_iff₀ (D.pos n)).mp (hn.le.trans (div_le_div_of_nonneg_right hs (D.pos n).le))

theorem outside (hw : Tendsto A.law atTop (𝓝 μ)) : D.UpperMass (A.support μ) := by
  intro U hU hsub δ hδ
  obtain ⟨f,hzero,hone,hf⟩ := exists_continuous_zero_one_of_isClosed
    (A.compact_support μ).isClosed hU.isClosed_compl
    (Set.disjoint_left.mpr (fun _ hx hno => hno (hsub hx)))
  have hi : (∫ x, f (A.read x) ∂(μ : Measure X)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae] with x hx
    exact hzero (Set.mem_image_of_mem A.read hx)
  have he := A.limit hw f f.continuous
  rw [hi,mul_zero] at he
  filter_upwards [he.eventually_lt_const hδ] with n hn
  intro B hB hno
  have hs := sum_le_sum_of_subset_of_nonneg (f:=fun i => f (D.pt n i)) hB
    (fun i _ _ => (hf _).1)
  have hh : (∑ i ∈ B, f (D.pt n i)) = ∑ _i ∈ B, (1:ℝ) :=
    sum_congr rfl (fun i hi => hone (hno i hi))
  rw [hh,sum_const,nsmul_eq_mul,mul_one] at hs
  exact hs.trans_lt ((div_lt_iff₀ (D.pos n)).mp hn)

end WindowEncoding

end Lift30
