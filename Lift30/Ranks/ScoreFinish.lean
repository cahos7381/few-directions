module

public import Lift30.Ranks.ScoreGrid

/-! # The second square limit supplies the local law and rules out a tangent witness -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open scoped ENNReal
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths

namespace Lift30

theorem PairCloud.CompactWindows.reindex {I J : Type*} {D : PairCloud I J}
    (h : D.CompactWindows) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    (D.reindex φ).CompactWindows := by
  obtain ⟨K,hK,hp⟩ := h.bounded
  obtain ⟨d,hd,hs⟩ := h.density
  exact ⟨⟨K,hK,fun n => hp (φ n)⟩,fun n => h.nonempty (φ n),d,hd,hs.comp hφ.tendsto_atTop⟩

namespace Second

variable {K J : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {R : Readout K} {w : World K} {u τ : ℤ → ℝ} {C : ℝ} {N : ℕ → ℕ}
  {S : Scene R w u τ J} {P : Packet R w N τ C} {ν : ProbabilityMeasure (World K)}

structure SquareInput (R : Readout K) (w : World K) (ν : ProbabilityMeasure (World K)) : Prop where
  typical : Typical w ν
  base : ∀ᵐ x ∂(ν:Measure (World K)), Base R x
  affine : AffineInput R ν

namespace Survey

variable (H : Survey S P)

def law {φ : ℕ → ℕ} (hφ : StrictMono φ) {π : ProbabilityMeasure (Layer K (8*C))}
    (hL : Square.PathLimit (N ∘ φ) (P.state ∘ φ) π)
    (hE : Extension R ν π) (hS : SquareInput R w ν) :
    LocalScoreLaw (H.grid.reindex φ hφ) (Layer K (8*C)) where
  μ := (100:ℝ≥0∞) • (π:Measure (Layer K (8*C)))
  finite := ⟨by simp⟩
  times := fun n => Tail.axis (5*N (φ n))
  tag := S.tag
  injective := S.inj
  covers := by
    filter_upwards [hφ.tendsto_atTop.eventually H.time_bounds] with n hn
    intro j hj
    have h := hn j hj
    simp only [Tail.axis,mem_Icc] at h ⊢
    omega
  sample := fun n t i => shift (t,(i:ℤ)-(5*N (φ n):ℕ)) (P.state (φ n))
  weak := fun f => hL.scaled (P.grows.comp hφ.tendsto_atTop) f
  score := R.score
  cont := fun B _ => R.continuous_score B
  bounded := by
    intro B _
    obtain ⟨D,hD,hb⟩ := hE.bounded hS.base B
    exact ⟨D,hD,Measure.ae_smul_measure hb _⟩
  affine := fun B _ => Measure.ae_smul_measure (hE.calibrated hS.base hS.affine B) _
  agrees := fun B _ m => hφ.tendsto_atTop.eventually (H.score_match B m)

theorem no_witness (hS : SquareInput R w ν)
    {ξ : Measure ℝ} [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (hξ : Set.Icc (-1:ℝ) 1 ∈ ae ξ) (hproj : H.cloud.ProductLimit ξ)
    {k : ℕ → J} {δ η β γ : ℝ} {W : Set J} {L : ℕ → Finset J}
    (hδ : 0 < δ) (hη : 0 < η) (hr : H.cloud.RichLabel k δ η)
    (hβ : 0 < β) (hγ : 0 < γ)
    (hL : ∀ n j, j ∈ L n → j ∈ W ∧ |τ (S.tag j)| ≤ N n)
    (hunit : ∀ n, HeavyBound (τ ∘ S.tag) (fun j => P.c n (S.tag j)) W (N n) 1)
    (hwitness : ∀ n, SingleWitness (τ ∘ S.tag) (fun j => P.c n (S.tag j)) W
      (L n) (N n) β γ (k n)) : False := by
  obtain ⟨φ,hφ,π,hl,he⟩ := P.extension hS.typical
  let A := H.law hφ hl he hS
  exact A.no_compact_witness (H.compact.reindex hφ) hξ (hproj.reindex hφ)
    hδ hη (hr.reindex hφ) hβ hγ (τ:=τ ∘ S.tag) (W:=W) (L:=L ∘ φ)
    (fun _ _ => rfl) (fun n => hL (φ n)) (fun n => hunit (φ n)) (fun n => hwitness (φ n))

end Survey
end Second
end Lift30
