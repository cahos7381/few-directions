module

public import Directions.Rigidity.MastPencil

/-!
# Rigidity reduces to the nullity of harmonic level sets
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


theorem from_cloud [IsProbabilityMeasure μ] (h : Cloud atTop Q Q μ C α 512)
    (hr : ∀ᶠ i in atTop, Regular (Q i)) (hd : AngularControl Q μ Λ)
    (hc : SurfaceClear μ) : PencilsAtAllScales μ Λ := by
  have := hd.law.finite
  have := (fully_active hd (central h hd.law hr (plain_clear hc))).2.2
  intro K hK
  let W := 512*K+512+1
  have hw : 512*K+512<W := lt_add_one _
  refine ⟨W,W+1,hw,lt_add_one _,?_⟩
  intro q hq S T U hs ht hu hst hsu hM p F hf x hx t ht'
  have he := samples h (by norm_num) hd.law.arc hr
    (Λ.ae_ne (-1)) hs ht hu hst hsu
  have hx' : |x|<K-1 := abs_lt.mpr hx
  apply he.pencil hf hw ht'.1 (by linarith only [hx',ht'.2]) (mul_pos hq.1 hM)
    (by simpa using mul_lt_mul_of_pos_right hq.2 hM) hc
  exact capped_constant μ (hs.union ht).measurable (Ioo_subset_Icc_self hq)

theorem all_scales (h : SharpCloud Q μ C α) (hd : AngularControl Q μ Λ)
    (hc : SurfaceClear μ) : PencilsAtAllScales μ Λ := by
  have := h.probability
  exact from_cloud h.cloud (Eventually.of_forall h.regular) hd hc

theorem ordinary (h : SharpCloud Q μ C α) (hd : AngularControl Q μ Λ)
    (hc : SurfaceClear μ) : OrdinaryCuts μ (chartLaw Λ) Set.univ :=
  pencils_ordinary h hd (all_scales h hd hc)

theorem impossible (h : SharpCloud Q μ C α) (hd : AngularControl Q μ Λ)
    (hc : SurfaceClear μ) : False :=
  ordinary_impossible h hd (plain_clear hc) (ordinary h hd hc)

theorem reduction (hc : ∀ {P : ℕ → Finset ℂ} {ν Γ : Measure ℂ} {D a : ℝ},
    SharpCloud P ν D a → AngularControl P ν Γ → AngularAbsolute ν Γ → SurfaceClear ν) :
    ∃ N, Jet.rigid_above N := by
  apply jamison_pencils_bridge
  intro P ν Γ D a hp hd
  have hs := hc hp hd (sharp_absolute hp hd)
  exact ⟨plain_clear hs,all_scales hp hd hs⟩

end Mast

end Directions
