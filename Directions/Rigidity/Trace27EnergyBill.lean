module

public import Directions.Rigidity.Trace27PartEnergy
public import Directions.Rigidity.Mantle27Cost

/-!
# Integrability and accounting for the angular budget
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace LayerBridge

open Filter Directions.Trace.Chord CutKernel SampleScreen Mantle
open scoped Topology Classical

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} {S T : Set ℂ}
    {G : Set ℝ} {o : ℂ} {s t x H : ℝ}
variable {C : ℝ} {𝒜 : Set (Set ℂ)} {R : (ℂ → ℝ) → ℂ → ℝ} {f g : ℂ → ℝ}
variable {A : Set ℂ} {J X Y : Set ℝ} {r L : ℝ} {F : ℂ → ENNReal}

def charge (μ : Measure ℂ) [IsFiniteMeasure μ] (o : ℂ) (H s : ℝ)
    (f g : ℂ → ℝ) (t : ℝ) :=
  energy (part μ o H s f t) (part μ o H s g t)

def Accounts (φ : ℝ → ℝ) (a : ℝ) : Prop := Integrable φ volume ∧ (∫ t, φ t) = a

variable {φ ψ : ℝ → ℝ} {a b : ℝ}

theorem Accounts.add (h : Accounts φ a) (h' : Accounts ψ b) :
    Accounts (fun t => φ t + ψ t) (a+b) :=
  ⟨h.1.add h'.1,by rw [integral_add h.1 h'.1,h.2,h'.2]⟩

theorem Accounts.sub (h : Accounts φ a) (h' : Accounts ψ b) :
    Accounts (fun t => φ t - ψ t) (a-b) :=
  ⟨h.1.sub h'.1,by rw [integral_sub h.1 h'.1,h.2,h'.2]⟩

theorem Accounts.scale (h : Accounts φ a) (c : ℝ) :
    Accounts (fun t => c * φ t) (c*a) :=
  ⟨h.1.const_mul _,by rw [integral_const_mul,h.2]⟩

theorem Accounts.scaleRight (h : Accounts φ a) (c : ℝ) :
    Accounts (fun t => φ t * c) (a*c) :=
  ⟨h.1.mul_const _,by rw [integral_mul_const,h.2]⟩

theorem Accounts.mono (h : Accounts φ a) (h' : Accounts ψ b) (hu : φ ≤ᵐ[volume] ψ) :
    a ≤ b := by
  rw [← h.2,← h'.2]
  exact integral_mono_ae h.1 h'.1 hu

theorem charge_accounts (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H)
    (hd : AngularData μ s C 𝒜 R) (he : Corresponds μ C R (edgeAt μ o H s))
    (hf : Fraction μ f) (hg : Fraction μ g) :
    Accounts (charge μ o H s f g) (rowPair μ C R f g) := by
  have hm := cost_meas μ o H s hf.measurable hg.measurable
  have hi := cost_integral he hf hg
  have hu : (∫⁻ t,cost μ o H s f g t) ≠ ⊤ := by rw [hi]; exact ENNReal.ofReal_ne_top
  have h : charge μ o H s f g =ᵐ[volume] fun t => (cost μ o H s f g t).toReal :=
    energy_eq_cost hh hb s hf hg
  refine ⟨(integrable_congr h).mpr (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hu),?_⟩
  rw [integral_congr_ae h,integral_toReal hm.aemeasurable (ae_lt_top hm hu),hi,
    ENNReal.toReal_ofReal (rowPair_nonneg hd hf hg)]

theorem mass_accounts (hh : 0 ≤ H) (hb : HorizontalBound (centered μ o) H)
    (hA : MeasurableSet A) (hl : A ⊆ eligible μ o H s) :
    Accounts (fun t => mass (part μ o H s (mark A) t)) (μ.real A) :=
  ⟨mass_integrable hh hb hA s,mass_integral hh hb hA hl⟩

end LayerBridge

end Trace
end Directions
