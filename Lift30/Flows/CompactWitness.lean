module

public import Lift30.Flows.ProjectionSupport

/-! # Automatic extraction of the marked spatial limit

The input about position and velocity alone is a product limit.
No convergence or stationarity is required of the extra marks in the
initial window, merely a compact range.
-/

@[expose] public section
noncomputable section
namespace Lift30

open Filter Topology Finset MeasureTheory

variable {I J : Type*} {D : PairCloud I J} {G : SortedGrid D}
    {φ : ℕ → ℕ} {δ η : ℝ} {k : ℕ → J}

def SortedGrid.reindex (G : SortedGrid D) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    SortedGrid (D.reindex φ) where
  width := G.width ∘ φ
  particle := G.particle ∘ φ
  sorted := fun n => G.sorted (φ n)
  injective := fun n => G.injective (φ n)
  inside := fun m => hφ.tendsto_atTop.eventually (G.inside m)
  captures := hφ.tendsto_atTop.eventually G.captures
  label_count := by
    obtain ⟨C,hC,hcount⟩ := G.label_count
    exact ⟨C,hC,hφ.tendsto_atTop.eventually hcount⟩
  grows := G.grows.comp hφ.tendsto_atTop

theorem PairCloud.RichLabel.reindex (hr : D.RichLabel k δ η) (hφ : StrictMono φ) :
    (D.reindex φ).RichLabel (k ∘ φ) δ η := hφ.tendsto_atTop.eventually hr

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]

def LocalScoreLaw.reindex (P : LocalScoreLaw G Ω) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    LocalScoreLaw (G.reindex φ hφ) Ω where
  μ := P.μ
  finite := P.finite
  times := P.times ∘ φ
  tag := P.tag
  injective := P.injective
  covers := hφ.tendsto_atTop.eventually P.covers
  sample := P.sample ∘ φ
  weak := fun f => (P.weak f).comp hφ.tendsto_atTop
  score := P.score
  cont := P.cont
  bounded := P.bounded
  affine := P.affine
  agrees := fun B hB m => hφ.tendsto_atTop.eventually (P.agrees B hB m)

structure PairCloud.CompactWindows (D : PairCloud I J) : Prop where
  bounded : ∃ K : Set MacroPoint, IsCompact K ∧ ∀ n i, i ∈ D.window n → D.pt n i ∈ K
  nonempty : ∀ n, (D.window n).Nonempty
  density : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n => ((D.window n).card:ℝ)/D.radius n) atTop (𝓝 c)

theorem PairCloud.CompactWindows.encoding (hc : D.CompactWindows) :
    ∃ K : Set MacroPoint, IsCompact K ∧ Nonempty (WindowEncoding D K) := by
  classical
  obtain ⟨K,hK,hpt⟩ := hc.bounded
  obtain ⟨i,hi⟩ := hc.nonempty 0
  let p : K := ⟨D.pt 0 i,hpt 0 i hi⟩
  obtain ⟨c,hc₀,hsize⟩ := hc.density
  let mark := fun n j => if h : j ∈ D.window n then (⟨D.pt n j,hpt n j h⟩:K) else p
  let read : C(K,MacroPoint) := ⟨Subtype.val,continuous_subtypeVal⟩
  refine ⟨K,hK,⟨mark,read,?_,hc.nonempty,c,hc₀,hsize⟩⟩
  intro n j hj
  simp [mark,read,hj]

variable [OpensMeasurableSpace Ω]

theorem LocalScoreLaw.no_compact_witness (P : LocalScoreLaw G Ω)
    (hc : D.CompactWindows)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hν : Set.Icc (-1:ℝ) 1 ∈ ae ν) (hproj : D.ProductLimit ν)
    {β γ : ℝ} {τ : J → ℝ} {W : Set J} {L : ℕ → Finset J}
    (hδ : 0 < δ) (hη : 0 < η) (hr : D.RichLabel k δ η)
    (hβ : 0 < β) (hγ : 0 < γ)
    (ht : ∀ n j, D.t n j = τ j/D.radius n)
    (hL : ∀ n j, j ∈ L n → j ∈ W ∧ |τ j| ≤ D.radius n)
    (hunit : ∀ n, HeavyBound τ (D.c n) W (D.radius n) 1)
    (hwitness : ∀ n, SingleWitness τ (D.c n) W (L n) (D.radius n) β γ (k n)) :
    False := by
  obtain ⟨K,hK,⟨A⟩⟩ := hc.encoding
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨μ,φ,hφ,hw⟩ := A.convergent_subseq
  exact (P.reindex φ hφ).no_empirical_witness (A.reindex φ hφ) hw hν
    (hproj.reindex hφ) hδ hη (hr.reindex hφ) hβ hγ (ht:=fun n => ht (φ n))
    (L:=L ∘ φ) (fun n => hL (φ n)) (fun n => hunit (φ n)) (fun n => hwitness (φ n))

end Lift30
