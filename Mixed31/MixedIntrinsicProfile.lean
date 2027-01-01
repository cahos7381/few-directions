/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.MixedNormalizedProfile
public import Mixed31.MixedCriterion
public import Mixed31.MixedRealInteger

@[expose] public section
noncomputable section

open Finset Filter
open scoped Classical Pointwise Topology

namespace Directions.Critical.ComplexGap.Mixed

open Fibres Levels Label RealModel
open Toric (ratios rank)

variable {d : ℕ} {T : Finset Point} {p z : Point}

/-- The axis criterion supplies all coordinates needed by the limit theorem.
The generators in the conclusion come from the coordinate construction. -/
theorem intrinsic_profile (h : Base T p z) (ha : AdmitsAxis (ratios T p) d) :
    ∃ (u : ℂ) (q : Fin d → ℂ) (f : ℕ) (B : Finset (Grid (d+1))) (ζ : ℂ) (N : ℕ),
      Coordinates (ratios T p) u q f B ∧ IsPrimitiveRoot ζ f ∧
      0 < N ∧ 0 < weightOf u ζ ∧
      Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^(d+1))
        atTop (𝓝 ((N:ℝ)/(d+1).factorial)) ∧
      Limit T (d+1) ((rank T p z:ℝ)*N*weightOf u ζ) := by
  have h₁ : 1 ∈ ratios T p :=
    mem_image.mpr ⟨p,h.first,div_self (h.ext _ h.first)⟩
  have hL : ∀ x ∈ ratios T p, x ≠ 0 := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    exact div_ne_zero (h.ext _ h.first) (h.ext _ hw)
  obtain ⟨u,q,f,B,hc⟩ := (admits_iff h₁ hL).mp ha
  have hz := Complex.isPrimitiveRoot_exp f hc.pos.ne'
  obtain ⟨N,hN,hv,hg,ht⟩ := normalized_profile h hc hz
  exact ⟨u,q,f,B,_,N,hc,hz,hN,hv,hg,ht⟩

/-- The same coefficient for Cartesian slopes of a real configuration.
The minimum on the left is over real baseline points. -/
theorem real_intrinsic_profile {S : Finset (ℝ × ℝ)}
    (h : Base (liftTemplate S) p z) (ha : AdmitsAxis (ratios (liftTemplate S) p) d) :
    ∃ (u : ℂ) (q : Fin d → ℂ) (f : ℕ) (B : Finset (Grid (d+1))) (ζ : ℂ) (N : ℕ),
      Coordinates (ratios (liftTemplate S) p) u q f B ∧ IsPrimitiveRoot ζ f ∧
      0 < N ∧ 0 < weightOf u ζ ∧
      Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^(d+1))
        atTop (𝓝 ((N:ℝ)/(d+1).factorial)) ∧
      ∀ mark : ℕ → Bool, Tendsto
        (fun k => normalized (d+1) k (Cartesian.leastExcess S k (mark k)))
        atTop (𝓝 ((rank (liftTemplate S) p z:ℝ)*N*weightOf u ζ)) := by
  obtain ⟨u,q,f,B,ζ,N,hc,hz,hN,hv,hg,ht⟩ := intrinsic_profile h ha
  refine ⟨u,q,f,B,ζ,N,hc,hz,hN,hv,hg,?_⟩
  intro mark
  simp_rw [Cartesian.least_eq]
  exact ht mark

end Directions.Critical.ComplexGap.Mixed
