/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.GradedBasis

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

open Real

/-- A uniform upper bound under algebraicity over d parameters, including d=0. -/
theorem transcendence_upper_at (he : ∀ z ∈ T, z.2 ≠ 0) (hp : p.2 ≠ 0)
    (q : Fin d → ℂ) (ha : ∀ z ∈ T, IsAlgebraic (Algebra.adjoin ℤ (Set.range q)) (p.2/z.2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      ∃ A : Finset ℂ, 0 ∈ A ∧ 1 ∈ A ∧ A.card = k ∧
        (excess A T:ℝ)^(d+1)*(1+log (1+k:ℝ)) ≤ C*(k:ℝ)^(d+1) := by
  have hs : ∀ z ∈ T.image (chart p), IsAlgebraic (Graded.Base q) z.1 := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact ha w hw
  obtain ⟨E⟩ := Graded.envelope hs
  exact Graded.order he hp rfl E

theorem transcendence_upper (he : ∀ z ∈ T, z.2 ≠ 0) (hp : p ∈ T)
    (q : Fin d → ℂ) (ha : ∀ z ∈ T, IsAlgebraic (Algebra.adjoin ℤ (Set.range q)) (p.2/z.2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      ∃ A : Finset ℂ, 0 ∈ A ∧ 1 ∈ A ∧ A.card = k ∧
        (excess A T:ℝ)^(d+1)*(1+log (1+k:ℝ)) ≤ C*(k:ℝ)^(d+1) :=
  transcendence_upper_at he (he _ hp) q ha

theorem field_upper (he : ∀ z ∈ T, z.2 ≠ 0) (hp : p ∈ T) (q : Fin d → ℂ)
    (ha : ∀ z ∈ T, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range q)) (p.2/z.2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      ∃ A : Finset ℂ, 0 ∈ A ∧ 1 ∈ A ∧ A.card = k ∧
        (excess A T:ℝ)^(d+1)*(1+log (1+k:ℝ)) ≤ C*(k:ℝ)^(d+1) :=
  transcendence_upper he hp q (fun z hz => (Graded.base_iff q _).mpr (ha z hz))

/-- Select a transcendence basis from the template itself and record both bounds.
The lower bound here is only asserted when the transcendence degree is positive. -/
theorem template_sandwich (he : ∀ z ∈ T, z.2 ≠ 0) (hp : p ∈ T)
    (hn : ∃ p ∈ T, ∃ z ∈ T, ∃ w ∈ T, determinant p z w ≠ 0) :
    ∃ d : ℕ, ∃ q : Fin d → ℂ, AlgebraicIndependent ℚ q ∧
      (∀ i, ∃ z ∈ T, p.2/z.2 = q i) ∧
      (∀ z ∈ T, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range q)) (p.2/z.2)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
        ∃ A : Finset ℂ, 0 ∈ A ∧ 1 ∈ A ∧ A.card = k ∧
          (excess A T:ℝ)^(d+1)*(1+log (1+k:ℝ)) ≤ C*(k:ℝ)^(d+1)) ∧
      (1 ≤ d → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℂ, 2 ≤ A.card →
        c * (A.card:ℝ)^d * (1+log (1+log (1+A.card:ℝ))) ≤
          (excess A T:ℝ)^d * (1+log (1+A.card:ℝ))) := by
  obtain ⟨d,q,hq,hr,ha⟩ := Graded.basis (T.image fun z => p.2/z.2)
  have hu i : ∃ z ∈ T, p.2/z.2 = q i := mem_image.mp (hr i)
  have hv : ∀ z ∈ T, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range q)) (p.2/z.2) :=
    fun z hz => ha _ (mem_image_of_mem (fun z => p.2/z.2) hz)
  refine ⟨d,q,hq,hu,hv,field_upper he hp q hv,fun hd => ?_⟩
  obtain ⟨c,hc,hl⟩ := independent_lower d hd
  exact ⟨c,hc,hl q he hn hq (fun i => ⟨p,hp,hu i⟩)⟩

end ComplexGap


end Directions.Critical
