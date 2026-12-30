module

public import Addenda.Results.JamisonMeshPeriod

/-!
# Powers of marked circle points detect joint grid divisibility
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Frequency

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
  {n m i j k l h N J M : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {R : Finset ℂ → Prop} {ι : Type} {a : ι} {f : ι → ℝ}

theorem point_integer {x : ℝ} : Copy.point x=1 ↔ ∃ t : ℤ,x=t := by
  rw [←point_zero]
  exact Approximation.turn_eq.trans (by simp)

theorem power_iff {b : ℤ} (hn : 0<N) :
    Copy.point ((b:ℝ)/N)^J=1 ↔ (N:ℤ)∣(J:ℤ)*b := by
  rw [point_pow,point_integer]
  have ht : (N:ℝ)≠0 := by positivity
  constructor
  · rintro ⟨t,he⟩
    rw [←mul_div_assoc,div_eq_iff ht,mul_comm (t:ℝ)] at he
    exact ⟨t,by exact_mod_cast he⟩
  rintro ⟨t,he⟩
  refine ⟨t,?_⟩
  rw [←mul_div_assoc,div_eq_iff ht,mul_comm (t:ℝ)]
  exact_mod_cast he

theorem all_powers (hu : UnitSet A) (ho : 1∈A) (ha : 5≤A.card) (hj : 0<J) :
    FitsOrder A J ↔ ∀ x∈A,x^J=1 := by
  constructor
  · rintro ⟨L,he⟩ x hx
    exact normalized_power hj ha hu ho hx he
  intro h
  refine ⟨AffineEquiv.refl ℝ ℂ,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (mem_roots hj).mpr (h y hy)

theorem indexed_powers {v : A → ℤ} (hn : 0<N) (hj : 0<J)
    (hu : UnitSet (A.image U)) (ho : 1∈A.image U) (ha : 5≤(A.image U).card)
    (hb : ∀ i : A,U i=Copy.point (fractions N v i)) :
    FitsOrder (A.image U) J ↔ ∀ i,(N:ℤ)∣(J:ℤ)*v i := by
  rw [all_powers hu ho ha hj]
  constructor
  · intro h i
    apply (power_iff hn).mp
    rw [←show U i=Copy.point ((v i:ℝ)/N) from hb i]
    exact h _ (mem_image_of_mem _ i.property)
  intro h x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [hb ⟨y,hy⟩]
  exact (power_iff hn).mpr (h ⟨y,hy⟩)

end Turn.Frequency

end Directions
