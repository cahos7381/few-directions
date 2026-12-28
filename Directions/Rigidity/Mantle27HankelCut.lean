module

public import Directions.Rigidity.Mantle27Near

/-!
# From the determinant pencil to an optimizer satisfying the angular cut
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Plex Real
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {s h L B : ℝ} {p q z w : ℂ}
variable {A D f g : ℂ → ℝ} {b : ℝ} {F : ℂ → ℂ} {r : ℕ → ℂ → ℝ}
variable {U V : Set ℝ} {T : ℝ} {χ : Measure ℝ} [IsFiniteMeasure χ]

def chargedValue (μ : Measure ℂ) (A D : ℂ → ℝ) (b : ℝ) (F : ℂ → ℂ)
    (χ : Measure ℝ) :=
  heightValue χ (fun s h => bestChart μ A D b F (liftZ s h))

def RealCut (μ : Measure ℂ) (A D : ℂ → ℝ) (b : ℝ) (F : ℂ → ℂ)
    (s : ℝ) (P : (ℂ → ℝ) → (ℂ → ℝ) → ℝ) (d : ℝ) : Prop :=
  ∃ f, Capped μ A b f ∧ projectedScore μ A D F s f = bestChart μ A D b F s ∧
    P f D + P f A - P f f ≤ d

theorem Pencil.off_real {G H : ℂ → ℝ} (hp : Pencil G s h)
    (he : ∀ z : ℂ, z.im ≠ 0 → G z = H z) : Pencil H s h := by
  obtain ⟨C,hC⟩ := hp.growth
  refine ⟨⟨C,fun z hz hn => by rw [← he z hn]; exact hC z hz hn⟩,?_⟩
  filter_upwards [hp.witness,self_mem_nhdsWithin] with a ha ha'
  obtain ⟨c,f,K,hk,hu,ht⟩ := ha
  refine ⟨c,f,K,hk,?_,?_⟩
  · intro z hz hn ε he'
    rw [← he z hn]
    exact hu z hz hn ε he'
  rw [← he _ (liftZ_nonreal s ha')]
  exact ht

omit [IsFiniteMeasure χ] in
theorem Landscape.pencil (hl : Landscape μ A D b B F r)
    (hp : Pencil (chargedValue μ A D b F χ) s h) :
    Pencil (heightValue χ (liftedValue μ A D F r)) s h := by
  apply hp.off_real
  intro z hz
  simp only [chargedValue,heightValue,liftedValue,hl.away_eq (liftZ_nonreal _ (abs_pos.mpr hz))]

theorem pencil_realCut (hp : PointLaw μ B)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ)
    (ha : Fraction μ A) (hd : Fraction μ D) (hb : ∃ f, Capped μ A b f)
    (hf : Continuous F) (hq : Quiet F B V)
    (hu : IsOpen U) (hc : IsCompact V) (ht : 0 < T)
    (hmarg : ∀ x ∈ U, Metric.closedBall x T ⊆ V)
    (hh : ∀ x ∈ U, ∀ t ∈ Ioo (0:ℝ) T, Pencil (chargedValue μ A D b F χ) x t) :
    ∀ᵐ s : ℝ, s ∈ U → ∀ C 𝒜 R, AngularData μ s C 𝒜 R →
      RealCut μ A D b F s (rowPair μ C R) ((χ.rnDeriv volume s).toReal) := by
  obtain ⟨r,hr⟩ := denseMask_exists hb
  have hl : Landscape μ A D b B F r := ⟨hp,ha,hd,hf,hr⟩
  have hW : ∀ᵐ x : ℝ, x ∈ V → x ∈ V ∩ regularSlopes σ :=
    (boxData_ae σ).mono fun x hx h => ⟨h,_,hx⟩
  have hy := (hl.heightBounds hv hq hc ht).select hl.lifted
    (hc.measurableSet.inter (measurable_regularSlopes σ)) hW inter_subset_left hc hu hmarg
    (fun x hx t ht' => hl.pencil (hh x hx t ht'))
  filter_upwards [hy,boxData_ae σ] with s hs hσ hsu C 𝒜 R hR
  obtain ⟨t,h₁,h₂⟩ := hs hsu
  have hV := hmarg s hsu (Metric.mem_closedBall_self ht.le)
  exact hl.cut hv hσ hq hV hR h₁ h₂

end Directions.Mantle
