module

public import Directions.Rigidity.OrchardSymbol

/-!
# The exchange threshold already attains the continuous maximum
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Orchard

open Filter MeasureTheory Set Mantle
open scoped Classical Topology
variable {Q R S : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β b c : ℝ} {x v : ℂ} {A D f g : ℂ → ℝ}
    {W Y : Set ℂ} {F : ℂ → ℂ}

open Plex Frost Canopy Fekete
variable [IsFiniteMeasure μ]

theorem sheet_score (hp : PointLaw μ B) (hv : v.im≠0)
    (ha : Fraction μ A) (hd : Fraction μ D) (hF : Continuous F) (hf : Capped μ A b f)
    (h : Cloud atTop Q R (partMeasure μ f) C α B)
    (hs : Continuous (sheet μ Λ A D F v)) :
    value (partMeasure μ f) v (sheet μ Λ A D F v) =
      b*Bearing.potential Λ v + projectedScore μ A D F v f := by
  have := isFiniteMeasure_of_le _ hf.fraction.part_le
  have hg := surface hp hv ha hd hF
  let Z := variation μ (logDistance (project v)) A D (externalAt F v) f 1
  have he (x : ℂ) : U (partMeasure μ f) v x + sheet μ Λ A D F v x =
      Bearing.potential Λ v + Z x := by
    simpa [add_comm, Z] using
      (sheet_variation (Λ:=Λ) (F:=F) ha hd hf.fraction v x 1)
  rw [value_eq h hv hs]
  simp_rw [he]
  have hi := (integrable_variation hg hf.fraction 1).mono_measure hf.fraction.part_le
  rw [integral_add (integrable_const _) hi,integral_const,smul_eq_mul,part_mass hf.fraction,
    hf.mass,hf.fraction.part_integral,variation_height hg hf.fraction]
  rfl

def exponent (μ Λ : Measure ℂ) (A D : ℂ → ℝ) (b : ℝ) (F : ℂ → ℂ) (v : ℂ) :=
  b*Bearing.potential Λ v + bestChart μ A D b F v

theorem ordered_exponent (hp : PointLaw μ B) (hv : v.im≠0)
    (ha : Fraction μ A) (hd : Fraction μ D) (hF : Continuous F)
    (h : Split Q R S (partMeasure μ A) ν b C α B)
    (hs : Continuous (sheet μ Λ A D F v))
    (ho : Ordered (partMeasure μ A) ν v (sheet μ Λ A D F v) c) :
    value ν v (sheet μ Λ A D F v) = exponent μ Λ A D b F v := by
  obtain ⟨f,hf,rfl⟩ := capped_exists ha h.le h.mass
  rw [sheet_score hp hv ha hd hF hf h.marked hs,ordered_best hp hv ha hd hF hf ho]
  rfl

end Orchard

end Directions
