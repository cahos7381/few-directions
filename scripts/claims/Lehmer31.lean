/-
Few Directions Project. Apache-2.0.
-/
import Lehmer31

open Finset Polynomial Directions.Critical.ComplexGap
open scoped Classical

namespace LehmerClient

noncomputable section

def MahlerGap : Prop :=
  ∃ b : ℝ, 1<b ∧ ∀ p : ℤ[X], p≠0 →
    1 < (p.map (algebraMap ℤ ℂ)).mahlerMeasure →
    b ≤ (p.map (algebraMap ℤ ℂ)).mahlerMeasure

def mark (p z : ℂ × ℂ) : Option ℂ :=
  if p.2=z.2 then none else some ((z.1-p.1)/(p.2-z.2))

def count (P : Finset (ℂ × ℂ)) :=
  (P.offDiag.image (fun t => mark t.1 t.2)).card

theorem three :
    (∃ C : ℝ, 0<C ∧ ∀ (q : ℂ) (A : Finset ℂ), 1<‖q‖ → 0∈A → 1∈A →
      let P := A.image (fun a => (a,(0:ℂ))) ∪ {(0,1),(-1,1),(0,q⁻¹)}
      (A.card:ℝ) ≤ C * ((count P - A.card - 1):ℕ) * (1+Real.log (1+A.card:ℝ))) ↔ MahlerGap :=
  triangle_iff_mahler_measure

theorem many :
    (∃ C : ℝ, 0<C ∧ ∀ (T : Finset (ℂ × ℂ)) (A : Finset ℂ),
      (∀ z∈T,z.2≠0) →
      (∃ p∈T, ∃ z∈T, ∀ n : ℕ, 0<n → (p.2/z.2)^n≠1) →
      (∃ p∈T, ∃ z∈T, ∃ w∈T,
        (z.1-p.1)*(w.2-p.2) - (z.2-p.2)*(w.1-p.1) ≠ 0) → 2≤A.card →
      let P := A.image (fun a => (a,(0:ℂ))) ∪ T
      (A.card:ℝ) ≤ C * ((count P - A.card - 1):ℕ) *
        (1+Real.log (1+(A.card:ℝ)/T.card))) ↔ MahlerGap := by
  rw [show MahlerGap ↔ DirectionGap from direction_iff_mahler_measure.symm]
  constructor
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC,fun T A ht => h T A ht.external ht.ratio ht.triangle⟩
  rintro ⟨C,hC,h⟩
  exact ⟨C,hC,fun T A he hr ht => h T A ⟨he,hr,ht⟩⟩

theorem plane_pair :
    (∃ C : ℝ, 0<C ∧ ∀ (A : Finset ℂ) (q : ℂ), 1<‖q‖ →
      (A.card:ℝ) ≤ C * (A.filter fun x => q*x ∉ A ∨ q*x+1 ∉ A).card *
        (1+Real.log (1+A.card:ℝ))) ↔ MahlerGap :=
  pair_iff_lehmer.trans lehmer_iff_mahler_measure

#print axioms plane_pair
#print axioms three
#print axioms many

end

end LehmerClient

#print axioms Directions.Critical.ComplexGap.direction_iff_mahler_measure
#print axioms Directions.Critical.ComplexGap.triangle_iff_mahler_measure
#print axioms Directions.Critical.ComplexGap.affine_iff_lehmer
#print axioms Directions.Critical.ComplexGap.growth_iff_lehmer
#print axioms Directions.Critical.ComplexGap.template_iff
#print axioms Directions.Critical.ComplexGap.inactive
#print axioms Directions.Critical.ComplexGap.largest_atom
#print axioms Directions.Critical.ComplexGap.fixed_estimate
#print axioms Directions.Critical.ComplexGap.growth_test
#print axioms Directions.Critical.ComplexGap.reciprocal_constant
#print axioms Directions.Critical.ComplexGap.digits_upper
#print axioms Directions.Critical.ComplexGap.scene_card
#print axioms Directions.Critical.ComplexGap.triangle_card
#print axioms Directions.Critical.ComplexGap.witness
#print axioms Directions.Critical.ComplexGap.lehmer_iff_no_approximation
#print axioms Directions.Critical.ComplexGap.similarity_iff_lehmer
#print axioms Directions.Critical.ComplexGap.pair_iff_lehmer
#print axioms Directions.Critical.ComplexGap.pair_constant
#print axioms Directions.Critical.ComplexGap.dobrowolski_explicit
#print axioms Directions.Critical.ComplexGap.unconditional_affine
#print axioms Directions.Critical.ComplexGap.unconditional_directions
#print axioms Directions.Critical.ComplexGap.Effective.word_count
#print axioms Directions.Critical.MeasureGrowth.digits_rate
#print axioms Directions.Critical.MeasureGrowth.digits_sandwich
