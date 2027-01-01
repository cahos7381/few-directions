/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Algebraic.CGAlgWords

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A finite integral envelope for the algebraic multipliers. -/

namespace ComplexGap

namespace Algebraic

variable {S : Finset Chart}

theorem rat_over_int : Algebra.IsAlgebraic ℤ ℚ := by
  refine ⟨fun x => IsAlgebraic.iff_exists_smul_integral.mpr ⟨(x.den:ℤ),?_,?_⟩⟩
  · exact_mod_cast x.den_ne_zero
  rw [zsmul_eq_mul,Int.cast_natCast,x.den_mul_eq_num]
  exact isIntegral_intCast _

theorem clear (ha : ∀ z∈S, IsAlgebraic ℚ z.1) :
    ∃ d : ℤ, d≠0 ∧ ∀ z∈S, IsIntegral ℤ ((d:ℂ)/z.1) := by
  have := rat_over_int
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert z S _ ih =>
    obtain ⟨d,hd,hh⟩ := ih (fun v hv => ha v (mem_insert_of_mem hv))
    obtain ⟨c,hc,hi⟩ := ((ha z (mem_insert_self _ _)).inv.restrictScalars ℤ).exists_integral_multiple
    rw [zsmul_eq_mul,←div_eq_mul_inv] at hi
    refine ⟨d*c,mul_ne_zero hd hc,?_⟩
    intro y hy
    rw [Int.cast_mul]
    rcases mem_insert.mp hy with rfl | hy
    · rw [mul_div_assoc]
      exact (isIntegral_intCast _).mul hi
    rw [mul_comm,mul_div_assoc]
    exact (isIntegral_intCast _).mul (hh _ hy)

/-- Each letter of P rescales to a word of bounded length under every cleared inverse. -/
structure Envelope (S : Finset Chart) where
  d : ℂ
  dn : d ≠ 0
  P : Finset ℂ
  C : ℕ
  hp : 0 < C
  seed : ∀ z∈S, z.2∈P
  up : ∀ x∈P, Word P (d*x) C
  step : ∀ z∈S, ∀ x∈P, Word P ((d/z.1)*x) C

theorem envelope (ha : ∀ z∈S, IsAlgebraic ℚ z.1) : Nonempty (Envelope S) := by
  obtain ⟨d,hd,hh⟩ := clear ha
  let W : Finset ℂ := insert (d:ℂ) (S.image fun z => (d:ℂ)/z.1)
  let R := Algebra.adjoin ℤ (↑W : Set ℂ)
  have hi : ∀ w∈(↑W : Set ℂ), IsIntegral ℤ w := by
    intro w hw
    rcases mem_insert.mp (show w∈W from hw) with rfl | hw
    · exact isIntegral_intCast d
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    exact hh _ hz
  have hr : Module.Finite ℤ R := Algebra.finite_adjoin_of_finite_of_isIntegral W.finite_toSet hi
  have hf : R.toSubmodule.FG := Module.Finite.iff_fg.mp hr
  obtain ⟨B,hB⟩ := hf
  let P := ((insert (1:ℂ) B) ×ˢ S).image fun p => p.1 * p.2.2
  have hmem : ∀ u∈insert 1 B, ∀ z∈S, u*z.2∈P := by
    intro u hu z hz
    exact mem_image.mpr ⟨(u,z),mem_product.mpr ⟨hu,hz⟩,rfl⟩
  have hprod : ∀ y∈(W ×ˢ P).image (fun t => t.1*t.2), ∃ m, Word P y m := by
    intro y hy
    obtain ⟨⟨w,x⟩,h,rfl⟩ := mem_image.mp hy
    obtain ⟨hw,hx⟩ := mem_product.mp h
    obtain ⟨⟨u,z⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,hz⟩ := mem_product.mp hp
    change u∈insert 1 B at hu
    have hw' : w∈R := Algebra.subset_adjoin hw
    have hu' : u∈R := by
      rcases mem_insert.mp hu with rfl | hu
      · exact R.one_mem
      rw [←R.mem_toSubmodule,←hB]
      exact Submodule.subset_span hu
    have he : w*u ∈ Submodule.span ℤ (↑B : Set ℂ) := by
      rw [hB,R.mem_toSubmodule]
      exact R.mul_mem hw' hu'
    change ∃ m, Word P (w*(u*z.2)) m
    rw [←mul_assoc]
    exact Word.of_span_mul he (fun b hb => hmem b (mem_insert_of_mem hb) z hz)
  obtain ⟨C,hC,hc⟩ := Word.uniform hprod
  have he : ∀ w∈W, ∀ x∈P, Word P (w*x) C :=
    fun w hw x hx => hc _ (mem_image.mpr ⟨(w,x),mem_product.mpr ⟨hw,hx⟩,rfl⟩)
  refine ⟨⟨d,by exact_mod_cast hd,P,C,hC,?_,he _ (mem_insert_self _ _),?_⟩⟩
  · intro z hz
    simpa only [one_mul] using hmem 1 (mem_insert_self _ _) z hz
  intro z hz
  exact he _ (mem_insert_of_mem (mem_image_of_mem _ hz))

end Algebraic

end ComplexGap

end Directions.Critical
