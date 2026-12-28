module

public import Directions.Rigidity.MastInterior

/-!
# The same sequence works at every nonreal point in the parameter disk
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

def Family (V : ℂ → ℝ) (v : ℂ) (K : ℝ) : Prop :=
  ∃ (a : ℕ → ℝ) (G : ℕ → ℂ → ℂ) (M : ℝ),
    (∀ᶠ i in atTop, 0 ≤ a i ∧ (∀ z : ℂ, ‖z‖≤K → AnalyticAt ℂ (G i) z) ∧
      G i v ≠ 0 ∧ ∀ z : ℂ, ‖z‖≤K → z.im ≠ 0 → G i z ≠ 0 →
        Mantle.score (a i) (G i) z ≤ M * light z) ∧
    (∀ z : ℂ, ‖z‖≤K → z.im ≠ 0 → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      G i z ≠ 0 → Mantle.score (a i) (G i) z ≤ V z + ε) ∧
    Tendsto (fun i => Mantle.score (a i) (G i) v) atTop (𝓝 (V v))

theorem Samples.family_of_hit (h : Samples Q H L J μ Λ S T U C α B)
    (hf : FieldVersion F W N p) (hw : B*K+B<W) (hk : ‖v‖≤K) (hv : v.im≠0)
    (hb : 0<b) (hl : b<μ.real (S∪T)) (hl' : b<1) (hp : Portion Q l b)
    (hh : Success Q H L J l r E F v (cost μ Λ S T U b F v) Z) :
    Family (level μ Λ S T U b F) v K := by
  obtain ⟨G,hg⟩ := h.functions hf hw Z
  obtain ⟨hn,ht⟩ := h.interior hf hw hk hv hb hh hg
  obtain ⟨hr,he,hz,_⟩ := hh
  obtain ⟨M,hm⟩ := uniform_growth h.domain h.regular h.apart hf.global
    ((norm_nonneg _).trans hk) he hp hl'
  refine ⟨fun i => scale (Q i),G,M,?_,?_,ht⟩
  · filter_upwards [hn,hm,hg] with i hi hu ha
    refine ⟨scale_pos _,ha.1,hi,?_⟩
    intro z hK hZ hG
    rw [Mantle.score,ha.2 z hZ]
    rw [ha.2 z hZ] at hG
    exact hu (hz i) z hZ hK hG
  intro z hK hZ ε hε
  exact h.boundary hf hw hK hZ hl hb hp hr he hz hg hε

theorem Samples.family (h : Samples Q H L J μ Λ S T U C α B)
    (hf : FieldVersion F W N p) (hw : B*K+B<W) (hk : ‖v‖≤K) (hv : v.im≠0)
    (hb : 0<b) (hl : b<μ.real (S∪T)) (hl' : b<1) (hc : SurfaceClear μ) :
    Family (level μ Λ S T U b F) v K := by
  have hp := Canopy.fraction h.domain.points hb
  obtain ⟨φ,r,E,Z,hφ,hZ⟩ := h.success hf hw hk hv hl hb hp hc
  exact (h.along hφ).family_of_hit hf hw hk hv hb hl hl' (hp.along hφ) hZ

end Mast

end Directions
