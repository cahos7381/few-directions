/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Coordinates.MixedProjection

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Lifting a horizontal basis inside the multiplier group. -/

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

theorem algebraic_power {R : Type*} [CommRing R] [NoZeroDivisors R] [Algebra R ℂ]
    (ha : IsAlgebraic R a) (t : ℤ) : IsAlgebraic R (a^t) := by
  cases t with
  | ofNat k => simpa using ha.pow k
  | negSucc k => rw [zpow_negSucc];exact (ha.pow _).inv

theorem horizontal_independent (ha : a≠0) (halg : IsAlgebraic ℚ a)
    (hi : AlgebraicIndependent ℚ g) (hm : 0<m)
    (hl : ∀ i,∃ b : Grid d,∃ t : ℤ,(mono q b)^m=a^t*g i^m) :
    AlgebraicIndependent ℚ q := by
  apply exchange hi
  intro i
  let R := Algebra.adjoin ℚ (Set.range q)
  obtain ⟨b,t,he⟩ := hl i
  have hq : ∀ j,IsAlgebraic R (q j) := fun j =>
    isAlgebraic_algebraMap (⟨_,Algebra.subset_adjoin (Set.mem_range_self j)⟩ : R)
  have hm' : ∀ U : Finset (Fin d),IsAlgebraic R (∏ j∈U,q j ^ b j) := by
    intro U
    induction U using Finset.induction_on with
    | empty => rw [prod_empty];exact isAlgebraic_one
    | @insert j U hj ih =>
      rw [prod_insert hj]
      exact (algebraic_power (hq j) (b j)).mul ih
  have halg' : IsAlgebraic R a := halg.extendScalars (algebraMap ℚ R).injective
  apply IsAlgebraic.of_pow hm
  have hs : (a^t)⁻¹*(mono q b)^m=g i^m := by
    rw [he,inv_mul_cancel_left₀ (zpow_ne_zero _ ha)]
  rw [←hs]
  exact (algebraic_power halg' _).inv.mul ((hm' univ).pow m)

theorem horizontal (ha : a≠0) (halg : IsAlgebraic ℚ a)
    (hi : AlgebraicIndependent ℚ g) (hg : ∀ i,g i∈generated L) (hm : 0<m) :
    ∃ q : Fin d → ℂ, AlgebraicIndependent ℚ q ∧ (∀ i,q i∈generated L) ∧
      ∀ b∈projection L ha hi m,∃ c : Grid d,∃ t : ℤ,(mono q c)^m=a^t*mono g b := by
  obtain ⟨F⟩ := projected_equiv ha hi hg hm
  let E := (projection L ha hi m).subtype.comp F.toLinearMap
  have hl (i : Fin d) : ∃ x∈generated L,∃ t : ℤ,x^m=a^t*mono g (E (unit i)) :=
    (F (unit i)).property
  choose q hq t hu using hl
  have hex (b : Grid d) (hb : b∈projection L ha hi m) :
      ∃ c : Grid d,∃ t : ℤ,(mono q c)^m=a^t*mono g b := by
    obtain ⟨c,hc⟩ := F.surjective ⟨b,hb⟩
    have he : E c=b := congrArg Subtype.val hc
    exact ⟨c,by rw [←he];exact lifted ha hi E hu c⟩
  refine ⟨q,horizontal_independent ha halg hi hm ?_,hq,hex⟩
  intro i
  obtain ⟨b,t,h⟩ := hex _ (projection_scale ha hi hg (unit i))
  rw [mono_nsmul,mono_unit hi] at h
  exact ⟨b,t,h⟩

end SplitAxis

end Mixed

end ComplexGap

end Directions.Critical
