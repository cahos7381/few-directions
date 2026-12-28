module

public import Directions.Rigidity.MastPair

/-!
# A fixed perturbation family and a matching continuous limit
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

def level (μ Λ : Measure ℂ) (S T U : Set ℂ) (b : ℝ) (F : ℂ → ℂ) :=
  chargedValue μ (mark (S∪T)) (mark U) b F (pencilCharge μ (chartLaw Λ) b S T)

def cost (μ Λ : Measure ℂ) (S T U : Set ℂ) (b : ℝ) (F : ℂ → ℂ) :=
  Orchard.exponent μ Λ (mark (S∪T)) (mark U) b F

def denom (μ : Measure ℂ) (S T : Set ℂ) :=
  Bearing.compensation (μ.restrict S) (μ.restrict T)

def area (L J : ℕ → Finset ℂ) (i : ℕ) := L i ∪ J i
def sign (L : ℕ → Finset ℂ) (i : ℕ) := Spire.signs (L i)
def raw (Q H L J : ℕ → Finset ℂ) (F : ℂ → ℂ) (l : ℕ → ℕ)
    (Z : (i : ℕ) → Matrix (Fin (l i)) (Fin (l i)) ℂ) (v : ℂ) (i : ℕ) :=
  (hankelOn (area L J i) v (Bearing.signed (Q i) (H i) (area L J i)
    (sign L i) F v) (l i) + Z i).det

def multiplier (L J : ℕ → Finset ℂ) (v : ℂ) (i : ℕ) :=
  Bearing.charge (area L J i) (sign L i) v

def matchAt (Q H L J : ℕ → Finset ℂ) (F : ℂ → ℂ) (l : ℕ → ℕ)
    (Z : (i : ℕ) → Matrix (Fin (l i)) (Fin (l i)) ℂ) (G : ℕ → ℂ → ℂ) (K : ℝ) :=
  ∀ᶠ i in atTop, (∀ z : ℂ, ‖z‖≤K → AnalyticAt ℂ (G i) z) ∧
    ∀ z : ℂ, z.im≠0 → G i z = multiplier L J z i * raw Q H L J F l Z z i

theorem Samples.cost_eq (h : Samples Q H L J μ Λ S T U C α B)
    (hb : 0≤b) (hf : FieldVersion F W N p) (hw : B*K+B<W) (hk : ‖v‖≤K) (hv : v.im≠0) :
    (cost μ Λ S T U b F v + denom μ S T v)/Real.pi = level μ Λ S T U b F v :=
  charged (point_law h.domain.points h.domain.positive) h.domain.law h.nonvertical h.left
    h.right hb hf hw hk hv _ _

theorem Samples.charge_limit (h : Samples Q H L J μ Λ S T U C α B) (hv : v.im≠0) :
    Tendsto (fun i => Real.log ‖multiplier L J v i‖ / ((Q i).card:ℝ)^2)
      atTop (𝓝 (denom μ S T v)) := by
  refine Bearing.charge_limit h.plus h.minus ?_ h.apart tendsto_const_nhds hv
  filter_upwards [h.regular,h.domain.domain.sub] with i hr hs using
    Spire.subset_regular hr hs

omit [IsFiniteMeasure μ] in
theorem Samples.functions (h : Samples Q H L J μ Λ S T U C α B)
    (hf : FieldVersion F W N p) (hw : B*K+B<W)
    (Z : (i : ℕ) → Matrix (Fin (l i)) (Fin (l i)) ℂ) :
    ∃ G, matchAt Q H L J F l Z G K := by
  let valid := fun (i : ℕ) (G : ℂ → ℂ) => (∀ z : ℂ, ‖z‖≤K → AnalyticAt ℂ G z) ∧
    ∀ z : ℂ, z.im≠0 → G z = multiplier L J z i * raw Q H L J F l Z z i
  have hG : ∀ᶠ i in atTop, ∃ G : ℂ → ℂ, valid i G := by
    filter_upwards [h.regular,h.domain.cover.sub,h.domain.order,
      h.domain.domain.sub,h.domain.points.bound] with i hr hs ha hu hb
    exact jamison_signed_normalized hr hs ha hf.localField hw (fun x hx => hb x (hu hx))
      (sign L i) (Z i)
  refine ⟨fun i => if h : ∃ G, valid i G then h.choose else 0,?_⟩
  filter_upwards [hG] with i hi
  change valid i (if h : ∃ G, valid i G then h.choose else 0)
  rw [dite_eq_left hi]
  exact hi.choose_spec

end Mast

end Directions
