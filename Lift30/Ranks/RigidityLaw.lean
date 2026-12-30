module

public import Lift30.Ranks.RigidityRows
public import Lift30.Flows.SupplyFrame

/-! # Tangent rigidity, finite frames and the cross-ratio number field

The hypotheses concern the unmarked spatial law, the heavy-label counts,
and affine rigidity in stationary marked extensions of the square law.
No derivative is required to be a measurable function of the original row. -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths

namespace Lift30.Second

variable {K J : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {R : Readout K} {w : World K} {u τ : ℤ → ℝ} {ν : ProbabilityMeasure (World K)}
  {S : Scene R w u τ J} {W : Set J} {η ρ M M' h g C β γ : ℝ}
  {b : Fin 6 → ℝ} {N : ℕ → ℕ}
  {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem BadRow.impossible (F : ∀ n, BadRow S W C β γ (N n)) (hN : Tendsto N atTop atTop)
    (hβ : 0 < β) (hγ : 0 < γ) (hB : Base R w) (ht : Row.Trend τ 1) (hf : S.full)
    (hL : LabelSupply S W η ρ M) (V : Row.Spatial (R.velocity w) Y)
    (hS : SquareInput R w ν) : False := by
  let H := BadRow.survey F hN hB ht hf
  obtain ⟨δ,hδ,hr⟩ := H.rich hL (fun n => (F n).k) (fun n => (F n).witness.1)
    (fun n => (F n).witness.2.1)
  let _ := V.probability
  let _ : NullSingletonClass V.ξ := V.diffuse
  refine H.no_witness hS (ξ:=V.ξ) V.bounded (H.projection V)
    hδ hL.gap hr hβ hγ (W:=W) (L:=fun n => (F n).L) (fun n => (F n).members) ?_ ?_
  · intro n
    rw [BadRow.reads]
    exact (F n).unit
  · intro n
    rw [BadRow.reads]
    exact (F n).witness

theorem Scene.rigidity (hB : Base R w) (ht : Row.Trend τ 1) (hf : S.full)
    (hL : LabelSupply S W η ρ M)
    (hA : Row.UniformBoxes (R.velocity w) u b h g ρ M')
    (V : Row.Spatial (R.velocity w) Y) (hS : SquareInput R w ν) :
    ClockRigidity (R.velocity w) (τ ∘ S.tag) S.edge := by
  intro A B d hd
  by_contra hn
  have hq : Nonquadratic (τ ∘ S.tag) d Set.univ := by
    rintro ⟨f,⟨a,b,c,hf'⟩,he⟩
    exact hn ⟨a,b,c,fun j => (he j (Set.mem_univ _)).trans (hf' _)⟩
  obtain ⟨C,β,γ,hβ,hγ,hrows⟩ := Scene.bad_rows hB hL hA (A:=A) (B:=B) hd hq
  obtain ⟨m,hm⟩ := eventually_atTop.mp hrows
  let F := fun n : ℕ => Classical.choice (hm (n+m) (by omega))
  exact BadRow.impossible F (tendsto_add_atTop_nat m) hβ hγ hB ht hf hL V hS

structure Conclusions (S : Scene R w u τ J) : Prop where
  rigidity : ClockRigidity (R.velocity w) (τ ∘ S.tag) S.edge
  field : NumberField (ratioField (τ ∘ S.tag))
  supply : ∃ (W : Set J) (b : Fin 6 → ℝ) (h g η ρ M : ℝ),
    TangentSupply (R.velocity w) u (τ ∘ S.tag) S.edge W b h g η ρ M

theorem Scene.conclusions (hB : Base R w) (ht : Row.Trend τ 1) (hf : S.full)
    (hG : ∀ ρ : ℝ, 0 < ρ → ∃ W η M, LabelSupply S W η ρ M)
    (V : Row.Spatial (R.velocity w) Y) (hS : SquareInput R w ν) : Conclusions S := by
  obtain ⟨b,h,g,ρ,M',hA⟩ := V.boxes S.trend
  obtain ⟨W,η,M,hL⟩ := hG ρ hA.density
  have hD := Scene.supply hB hL hA
  have hr := Scene.rigidity hB ht hf hL hA V hS
  have hF := hD.boxes.ratio_numberField (show (0:ℤ) ≠ 1 by decide)
    (S.active hB) hD.secant hr
  exact ⟨hr,hF,W,b,h,g,η,ρ,max M M',hD⟩

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem Conclusions.frames (h : Conclusions S) :
    ∃ W : Set J, ∃ M : ℝ, (∀ r, (labelWindow (τ ∘ S.tag) W r).Finite) ∧
      (∀ k ∈ W, M < |τ (S.tag k)| → ∃ p q, p ≠ q ∧ S.edge p q k ∧
        MarkedFrame (R.velocity w) u (τ ∘ S.tag) S.edge
          {j | j ∈ W ∧ |τ (S.tag j)| < |τ (S.tag k)|} {p,q}) ∧
      (∀ p q r, MarkedFrame (R.velocity w) u (τ ∘ S.tag) S.edge W {p,q,r}) := by
  obtain ⟨W,b,a,g,η,ρ,M,hD⟩ := h.supply
  exact ⟨W,M,hD.finite,hD.shorten_frame S.reverse,hD.cover_frame S.reverse⟩

end Lift30.Second
