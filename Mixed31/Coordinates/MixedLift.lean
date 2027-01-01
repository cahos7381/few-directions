/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Coordinates.MixedHorizontal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Combining the projected basis with its saturated kernel. -/

namespace ComplexGap

namespace Mixed

open Label IntermediateField
open scoped Pointwise Topology

variable {L : Finset ℂ} {u : ℂ} {d f n m : ℕ} {q : Fin d → ℂ}
  {B : Finset (Grid (d+1))}

namespace SplitAxis

open Shape
variable {a u x : ℂ} {g : Fin d → ℂ}

open Toric.Basis

def axes (u : ℂ) (q : Fin d → ℂ) : Fin (d+1) → ℂ := Fin.cons u q

theorem basis (ha : a≠0) (hag : a∈generated L) (hai : Infinite a)
    (halg : IsAlgebraic ℚ a) (hi : AlgebraicIndependent ℚ g)
    (hg : ∀ i,g i∈generated L) (hm : 0<m)
    (hp : ∀ x∈L,∃ b : Grid (d+1),x^m=mono (axes a g) b) :
    ∃ u : ℂ,∃ q : Fin d → ℂ,u≠0 ∧ Infinite u ∧ IsAlgebraic ℚ u ∧
      (∃ j : ℕ,0<j ∧ j∣m ∧ u^m=a^j) ∧ AlgebraicIndependent ℚ⟮u⟯ q ∧
      (∀ i,axes u q i∈generated L) ∧
      ∀ x∈L,∃ c : Grid (d+1),x^m=(mono (axes u q) c)^m := by
  obtain ⟨u,hug,hu,hui,hua,hup,hkernel⟩ := vertical ha hag hai halg hm
  obtain ⟨q,hq,hqg,hproject⟩ := horizontal ha halg hi hg hm
  have := isAlgebraic_adjoin_simple hua.isIntegral
  refine ⟨u,q,hu,hui,hua,hup,hq.extendScalars _,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa [axes] using hug
    | succ i => simpa [axes] using hqg i
  intro x hx
  obtain ⟨b,hb⟩ := hp x hx
  rw [axes,mono_cons] at hb
  have hxg := gen hx
  let z : Grid d := fun i => b i.succ
  have hz : z∈projection L ha hi m := ⟨x,hxg,b 0,hb⟩
  obtain ⟨c,t,he⟩ := hproject z hz
  have hc : mono g z≠0 := Toric.mono_nonzero hi z
  have hy : (x/mono q c)^m=a^(b 0-t) := by
    rw [div_pow,hb,he,zpow_sub₀ ha]
    exact mul_div_mul_right _ _ hc
  have hy' : x/mono q c∈generated L := by
    rw [div_eq_mul_inv]
    exact mul_mem hxg (Toric.Basis.inv_mem (mono_mem hqg _))
  obtain ⟨w,hw⟩ := hkernel _ hy' _ hy
  refine ⟨Fin.cons w c,?_⟩
  rw [axes,mono_cons]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [mul_pow,←hw,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ (Toric.mono_nonzero hq c))]

end SplitAxis

end Mixed

end ComplexGap

end Directions.Critical
