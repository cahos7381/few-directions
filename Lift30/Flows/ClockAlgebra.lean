module

public import Lift30.Flows.Constants

/-! # Passing from rigidity of labelled secants to one number field -/

@[expose] public section

namespace Lift30

variable {K L I J : Type*} [Field K] [Field L]

/-- Taking a field derivation gives one permissible formal perturbation. -/
theorem derivative_secant (D : Derivation ℤ K K) (f : K →+* L)
    {v w u z t : K} (h : u-z = t*(v-w)) :
    f (D u) - f (D z) - f t * (f (D v) - f (D w)) =
      (f v - f w) * f (D t) := by
  have h' := congrArg D h
  rw [Derivation.map_sub, Derivation.leibniz, Derivation.map_sub, smul_eq_mul,
      smul_eq_mul] at h'
  rw [← map_sub, h', map_add, map_mul, map_mul, map_sub, map_sub, add_sub_cancel_left]

variable [CharZero K] [Algebra.EssFiniteType ℚ K]

/-- All clock cross-ratios lie in one number field.  The geometric input
can be applied after embedding the finitely generated field into the reals. -/
theorem clock_numberField (v u : I → K) (t : J → K) (E : I → I → J → Prop)
    (f : K →+* L)
    (h : ∀ i j k, E i j k → u i - u j = t k * (v i - v j))
    (hr : ClockRigidity (f ∘ v) (f ∘ t) E) :
    NumberField (algebraicClosure ℚ K) ∧
      ∀ i j k l, crossRatio (t i) (t j) (t k) (t l) ∈ algebraicClosure ℚ K := by
  refine ⟨constants_numberField K, fun i j k l => mem_algebraicClosure_iff.mpr ?_⟩
  apply crossRatio_isAlgebraic_of_map f (Set.range t) _
    (Set.mem_range_self i) (Set.mem_range_self j) (Set.mem_range_self k)
    (Set.mem_range_self l)
  intro D
  obtain ⟨a,b,c,hD⟩ := hr (fun x => f (D (v x))) (fun x => f (D (u x)))
    (fun x => f (D (t x))) (fun x y z he => derivative_secant D f (h x y z he))
  exact ⟨a, b, c, fun _ ⟨m, hm⟩ => hm ▸ hD m⟩

end Lift30
