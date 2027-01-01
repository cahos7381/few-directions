/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Coordinates.MixedGenerate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Intrinsic coordinates for a multiplier group with one algebraic direction. -/

namespace ComplexGap

namespace Mixed

open Label IntermediateField
open scoped Pointwise Topology

variable {L : Finset ℂ} {u : ℂ} {d f n m : ℕ} {q : Fin d → ℂ}
  {B : Finset (Grid (d+1))}

open Shape
variable {a : ℂ} {g : Fin d → ℂ}

/-- The original algebraic element is a positive power of the primitive axis,
up to a phase in the multiplier group. -/
theorem coordinates_oriented (h₁ : 1∈L) (hL : ∀ x∈L,x≠0)
    (hi : AlgebraicIndependent ℚ g) (hg : ∀ i,g i∈generated L)
    (ha : a∈generated L) (halg : IsAlgebraic ℚ a) (ha₀ : a≠0) (hai : Infinite a)
    (ht : ∀ x∈L,GrowthTypes.Tied (Fin.cons a g) x) :
    ∃ (u : ℂ) (q : Fin d → ℂ) (f : ℕ) (B : Finset (Grid (d+1))),
      Coordinates L u q f B ∧ ∃ h : ℕ,0<h ∧ ∃ τ : ℂ,τ^f=1 ∧ a=τ*u^h := by
  obtain ⟨m,hm,hpow⟩ := GrowthTypes.common_power ht
  obtain ⟨u,q,hu,hui,hua,⟨j,hj,hdiv,he⟩,hq,hgen,hp⟩ :=
    SplitAxis.basis ha₀ ha hai halg hi hg hm hpow
  obtain ⟨f,B,h⟩ := SplitAxis.assemble h₁ hL hu hui hua hq hgen hm hp
  obtain ⟨t,ht⟩ := hdiv
  have ht' : 0<t := Nat.pos_of_ne_zero (fun hz => by rw [hz,mul_zero] at ht;omega)
  have hu' : u∈generated L := by simpa using h.free 0
  have hn := pow_ne_zero t hu
  refine ⟨u,q,f,B,h,t,ht',a/u^t,h.intrinsic.mpr ⟨?_,m,hm,?_⟩,(div_mul_cancel₀ _ hn).symm⟩
  · rw [div_eq_mul_inv]
    exact mul_mem ha (Toric.Basis.inv_mem (pow_mem hu' t))
  rw [div_pow,pow_right_comm u t m,he,←pow_mul,←ht,div_self (pow_ne_zero _ ha₀)]

theorem coordinates (h₁ : 1∈L) (hL : ∀ x∈L,x≠0)
    (hi : AlgebraicIndependent ℚ g) (hg : ∀ i,g i∈generated L)
    (ha : a∈generated L) (halg : IsAlgebraic ℚ a) (ha₀ : a≠0) (hai : Infinite a)
    (ht : ∀ x∈L,GrowthTypes.Tied (Fin.cons a g) x) :
    ∃ (u : ℂ) (q : Fin d → ℂ) (f : ℕ) (B : Finset (Grid (d+1))),
      Coordinates L u q f B := by
  obtain ⟨u,q,f,B,h,_⟩ := coordinates_oriented h₁ hL hi hg ha halg ha₀ hai ht
  exact ⟨u,q,f,B,h⟩

end Mixed

end ComplexGap

end Directions.Critical
