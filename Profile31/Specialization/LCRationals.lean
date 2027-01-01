/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Specialization.LCAvoid

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Rays

/-! Rational points off all the forbidden hyperplanes. -/

variable {ι : Type} [Fintype ι]

theorem avoid {U : Set (ι → ℝ)} (ho : IsOpen U) (hn : U.Nonempty)
    (S : Finset ((ι →₀ ℕ) × (ι →₀ ℕ))) (hs : ∀ p∈S, p.1≠p.2) :
    ∃ r : ι → ℚ, (fun i => (r i:ℝ)) ∈ U ∧
      ∀ p∈S, value p.1 (fun i => r i) ≠ value p.2 (fun i => r i) := by
  induction S using Finset.induction_on generalizing U with
  | empty =>
    have hd : DenseRange (fun r : ι → ℚ => fun i => (r i:ℝ)) :=
      DenseRange.piMap (f:=fun _ : ι => (Rat.cast : ℚ → ℝ)) fun _ => Rat.denseRange_cast
    obtain ⟨r,hr⟩ := hd.exists_mem_open ho hn
    exact ⟨r,hr,by simp⟩
  | @insert p S _ ih =>
    have hu := improve ho hn (hs p (mem_insert_self ..))
    have hv : IsOpen {x | value p.1 x ≠ value p.2 x} :=
      isOpen_ne_fun (continuous_value _) (continuous_value _)
    obtain ⟨r,⟨hr,hh⟩,hv⟩ := ih (ho.inter hv) hu (fun y hy => hs y (mem_insert_of_mem hy))
    refine ⟨r,hr,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact hh
    exact hv _ hy

theorem clear (r : ι → ℚ) : ∃ (l : ℝ) (a : ι → ℤ), 0<l ∧ ∀ i, (a i:ℝ)*l = r i := by
  let N := ∏ i, (r i).den
  have hn : 0<N := prod_pos fun _ _ => Rat.den_pos _
  have hd (i : ι) : ∃ b : ℕ, N = (r i).den*b :=
    dvd_prod_of_mem (fun i => (r i).den) (mem_univ i)
  choose b hb using hd
  refine ⟨(N:ℝ)⁻¹,(fun i => (r i).num*b i),by positivity,?_⟩
  intro i
  rw [←div_eq_mul_inv,Rat.cast_def,div_eq_div_iff (by positivity) (by positivity),hb i]
  push_cast
  ring

end Rays

end ComplexGap

end Directions.Critical
