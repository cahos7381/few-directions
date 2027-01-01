/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.GradedModule

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Graded
open Algebraic
variable {P Q : Finset ℂ} {x y u : ℂ} {a b L : ℕ}

/-! The integral envelope of CGAlgEnvelope over a polynomial coefficient ring.
Neither the specialization q nor the letter set is required to be independent. -/

abbrev Base (q : Fin d → ℂ) := Algebra.adjoin ℤ (Set.range q)

theorem clear (ha : ∀ z ∈ S, IsAlgebraic (Base q) z.1) :
    ∃ D : Base q, D ≠ 0 ∧ ∀ z ∈ S, IsIntegral (Base q) ((D:ℂ)/z.1) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert z S _ ih =>
    obtain ⟨D, hD, hh⟩ := ih (fun v hv => ha v (mem_insert_of_mem hv))
    obtain ⟨c, hc, hi⟩ := (ha z (mem_insert_self _ _)).inv.exists_integral_multiple
    change IsIntegral (Base q) ((c:ℂ)*z.1⁻¹) at hi
    rw [← div_eq_mul_inv] at hi
    refine ⟨D*c, mul_ne_zero hD hc, ?_⟩
    intro y hy
    change IsIntegral (Base q) ((D:ℂ)*(c:ℂ)/y.1)
    rcases mem_insert.mp hy with rfl | hy
    · rw [mul_div_assoc]
      exact (isIntegral_algebraMap (x:=D)).mul hi
    rw [mul_comm, mul_div_assoc]
    exact (isIntegral_algebraMap (x:=c)).mul (hh _ hy)

/-- Simultaneous bounds on coordinate degree and coefficient sum for one cleared step. -/
structure Envelope (q : Fin d → ℂ) (S : Finset Chart) where
  D : ℂ
  dn : D ≠ 0
  P : Finset ℂ
  C : ℕ
  hp : 0 < C
  seed : ∀ z ∈ S, z.2 ∈ P
  up : ∀ x ∈ P, Word (letters q P C) (D*x) C
  step : ∀ z ∈ S, ∀ x ∈ P, Word (letters q P C) ((D/z.1)*x) C

theorem envelope (ha : ∀ z ∈ S, IsAlgebraic (Base q) z.1) : Nonempty (Envelope q S) := by
  obtain ⟨D, hD, hh⟩ := clear ha
  let W : Finset ℂ := insert (D:ℂ) (S.image fun z => (D:ℂ)/z.1)
  let R := Algebra.adjoin (Base q) (↑W : Set ℂ)
  have hi : ∀ w ∈ (↑W : Set ℂ), IsIntegral (Base q) w := by
    intro w hw
    rcases mem_insert.mp (show w∈W from hw) with rfl | hw
    · exact isIntegral_algebraMap (x:=D)
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
    exact hh _ hz
  have hr : Module.Finite (Base q) R :=
    Algebra.finite_adjoin_of_finite_of_isIntegral W.finite_toSet hi
  have hf : R.toSubmodule.FG := Module.Finite.iff_fg.mp hr
  obtain ⟨B, hB⟩ := hf
  let P := ((insert (1:ℂ) B) ×ˢ S).image fun p => p.1 * p.2.2
  have hmem : ∀ u ∈ insert 1 B, ∀ z ∈ S, u*z.2 ∈ P := by
    intro u hu z hz
    exact mem_image.mpr ⟨(u,z), mem_product.mpr ⟨hu,hz⟩, rfl⟩
  have hprod : ∀ y ∈ (W ×ˢ P).image (fun t => t.1*t.2), Generated q P y := by
    intro y hy
    obtain ⟨⟨w,x⟩, h, rfl⟩ := mem_image.mp hy
    obtain ⟨hw, hx⟩ := mem_product.mp h
    obtain ⟨⟨u,z⟩, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hu, hz⟩ := mem_product.mp hp
    change u ∈ insert 1 B at hu
    have hw' : w ∈ R := Algebra.subset_adjoin hw
    have hu' : u ∈ R := by
      rcases mem_insert.mp hu with rfl | hu
      · exact R.one_mem
      rw [←R.mem_toSubmodule, ←hB]
      exact Submodule.subset_span hu
    have he : w*u ∈ Submodule.span (Base q) (↑B : Set ℂ) := by
      rw [hB, R.mem_toSubmodule]
      exact R.mul_mem hw' hu'
    change Generated q P (w*(u*z.2))
    rw [←mul_assoc]
    exact Generated.of_span_mul he (fun b hb => hmem b (mem_insert_of_mem hb) z hz)
  obtain ⟨C, hC, hc⟩ := Generated.uniform hprod
  have he : ∀ w ∈ W, ∀ x ∈ P, Word (letters q P C) (w*x) C :=
    fun w hw x hx => hc _ (mem_image.mpr ⟨(w,x),mem_product.mpr ⟨hw,hx⟩,rfl⟩)
  refine ⟨⟨D, fun h => hD (Subtype.ext h), P, C, hC, ?_, he _ (mem_insert_self _ _), ?_⟩⟩
  · intro z hz
    simpa only [one_mul] using hmem 1 (mem_insert_self _ _) z hz
  intro z hz
  exact he _ (mem_insert_of_mem (mem_image_of_mem _ hz))

end Graded

end ComplexGap


end Directions.Critical
