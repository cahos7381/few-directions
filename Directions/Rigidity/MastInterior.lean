module

public import Directions.Rigidity.MastBoundary

/-!
# Attainment at one nonreal parameter by a fixed analytic sequence
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mast

open Filter MeasureTheory Set Mantle Plex Frost BandGap Orchard
open scoped Classical Topology
variable {μ ν ρ Λ : Measure ℂ} {σ : Measure ℝ} {S T U : Set ℂ}
  {Q H R L J : ℕ → Finset ℂ} {C α B b E M K W : ℝ} {v z x y : ℂ}
  {P D A : Finset ℂ} {a f g : ℂ → ℝ} {F : ℂ → ℂ} {l r φ : ℕ → ℕ}
  {ω : ℕ → ℂ → ℂ}
open Sail Trace.SampleScreen Trace.LayerBridge Wiring Canopy Fekete
variable {p : Polynomial ℝ} {N s t q : ℝ} {χ : Set ℂ}

variable [IsFiniteMeasure μ]
variable {Z : (i : ℕ) → Matrix (Fin (l i)) (Fin (l i)) ℂ}
  {G : ℕ → ℂ → ℂ}

def Success (Q H L J : ℕ → Finset ℂ) (l r : ℕ → ℕ) (E : ℝ) (F : ℂ → ℂ)
    (v : ℂ) (d : ℝ) (Z : (i : ℕ) → Matrix (Fin (l i)) (Fin (l i)) ℂ) :=
  Hit Q (area L J) l r E (fun _ => v) (weights Q H (area L J) (sign L) F (fun _ => v)) d Z

theorem Samples.success (h : Samples Q H L J μ Λ S T U C α B)
    (hf : FieldVersion F W N p) (hw : B*K+B<W) (hk : ‖v‖≤K) (hv : v.im≠0)
    (hl : b<μ.real (S∪T)) (hb : 0<b) (hp : Portion Q l b) (hc : SurfaceClear μ) :
    ∃ (φ r : ℕ → ℕ) (E : ℝ) (Z : (i : ℕ) → Matrix (Fin (l (φ i))) (Fin (l (φ i))) ℂ),
      StrictMono φ ∧ Success (Q ∘ φ) (H ∘ φ) (L ∘ φ) (J ∘ φ)
        (l ∘ φ) r E F v (cost μ Λ S T U b F v) Z := by
  have ha (x) (hx : x ∈ live μ) : AnalyticAt ℂ F (project v x) := by
    have hx' := live_closed_test hx continuous_norm h.domain.points.compact
    apply hf.localField.analyticAt
    exact Metric.isOpen_ball.mem_nhds (by simpa using project_disk hw hx' hk)
  obtain ⟨φ,r,E,Z,hφ,hZ⟩ := h.domain.hit (tendsto_const_nhds (x:=v)) hv hf.global
    hp hb (h.available hl) hc ha
  refine ⟨φ,r,E,Z,hφ,?_⟩
  unfold Success area sign cost weights
  simp only [Function.comp_def] at hZ ⊢
  exact hZ

theorem Samples.interior (h : Samples Q H L J μ Λ S T U C α B)
    (hf : FieldVersion F W N p) (hw : B*K+B<W) (hk : ‖v‖≤K) (hv : v.im≠0) (hb : 0<b)
    (hh : Success Q H L J l r E F v (cost μ Λ S T U b F v) Z)
    (hg : matchAt Q H L J F l Z G K) :
    (∀ᶠ i in atTop, G i v≠0) ∧
    Tendsto (fun i => Mantle.score (scale (Q i)) (G i) v)
      atTop (𝓝 (level μ Λ S T U b F v)) := by
  have h₁ : ∀ i, raw Q H L J F l Z v i ≠ 0 := hh.2.2.2.1
  have h₂ (i) : multiplier L J v i ≠ 0 := Bearing.charge_ne hv _ _
  have h₃ : Tendsto (fun i => Real.log ‖raw Q H L J F l Z v i‖ / ((Q i).card:ℝ)^2)
      atTop (𝓝 (cost μ Λ S T U b F v)) := hh.2.2.2.2
  constructor
  · filter_upwards [hg] with i hi
    rw [hi.2 v hv]
    exact mul_ne_zero (h₂ _) (h₁ _)
  rw [← h.cost_eq hb.le hf hw hk hv]
  apply ((h₃.add (h.charge_limit hv)).div_const Real.pi).congr'
  filter_upwards [hg,h.domain.points.card_pos] with i hi hn
  dsimp only [Mantle.score]
  rw [hi.2 v hv,scale_log hn (h₂ _) (h₁ _)]

end Mast

end Directions
