module

public import Lift30.Flows.CrossRatio
public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic.Ring

/-!
# Infinitesimal projective rigidity forces algebraic cross-ratios

A derivative on a domain extends to its fraction field.  Applying this to one
coordinate of a transcendence basis and then using the finite algebraic extension
of differential fields detects every transcendental element.
-/

@[expose] public section

noncomputable section
namespace Lift30

section Fraction

variable {R : Type*} [CommRing R] [IsDomain R]
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]

/-- Clearing denominators for a value and its proposed derivative. -/
def FracJet (D : Derivation ℤ R R) (x y : F) : Prop :=
  ∃ a b : R, algebraMap R F b ≠ 0 ∧
    algebraMap R F a = x * algebraMap R F b ∧
    algebraMap R F (D a) = y * algebraMap R F b + x * algebraMap R F (D b)

theorem fracJet_exists (D : Derivation ℤ R R) (x : F) :
    ∃ y : F, FracJet D x y := by
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective R x
  have hb' : algebraMap R F b ≠ 0 :=
    mt IsFractionRing.to_map_eq_zero_iff.mp (nonZeroDivisors.ne_zero hb)
  refine ⟨(algebraMap R F (D a) - x * algebraMap R F (D b)) / algebraMap R F b,
    a, b, hb', (div_eq_iff hb').mp e, ?_⟩
  rw [div_mul_cancel₀ _ hb', sub_add_cancel]

omit [IsDomain R] in
theorem FracJet.unique {D : Derivation ℤ R R} {x y z : F}
    (hy : FracJet D x y) (hz : FracJet D x z) : y = z := by
  obtain ⟨a, b, hb, ea, ed⟩ := hy
  obtain ⟨c, d, hd, ec, ef⟩ := hz
  have h : a * d = c * b := by
    apply IsFractionRing.injective R F
    rw [map_mul, map_mul, ea, ec]
    ring
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  calc
    y * (algebraMap R F b * algebraMap R F d) =
        (algebraMap R F (D (a*d))) -
          x * (algebraMap R F b * algebraMap R F (D d) +
              algebraMap R F d * algebraMap R F (D b)) := by
                simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, ea, ed]
                ring
    _ = z * (algebraMap R F b * algebraMap R F d) := by
      rw [h]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, ec, ef]
      ring

omit [IsDomain R] [IsFractionRing R F] in
theorem FracJet.add {D : Derivation ℤ R R} {x y u v : F}
    (hx : FracJet D x u) (hy : FracJet D y v) : FracJet D (x+y) (u+v) := by
  obtain ⟨a, b, hb, ea, ed⟩ := hx
  obtain ⟨c, d, hd, ec, ef⟩ := hy
  refine ⟨a*d + c*b, b*d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_, ?_⟩
  · simp only [map_add, map_mul, ea, ec]
    ring
  · simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, ea, ec, ed, ef]
    ring

omit [IsDomain R] [IsFractionRing R F] in
theorem FracJet.mul {D : Derivation ℤ R R} {x y u v : F}
    (hx : FracJet D x u) (hy : FracJet D y v) : FracJet D (x*y) (x*v+y*u) := by
  obtain ⟨a, b, hb, ea, ed⟩ := hx
  obtain ⟨c, d, hd, ec, ef⟩ := hy
  refine ⟨a*c, b*d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_, ?_⟩
  · simp only [map_mul, ea, ec]
    ring
  · simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, ea, ec, ed, ef]
    ring

omit [IsDomain R] [IsFractionRing R F] in
theorem FracJet.from_ring (D : Derivation ℤ R R) (a : R) :
    FracJet D (algebraMap R F a) (algebraMap R F (D a)) :=
  ⟨a, 1, by simp, by simp, by simp⟩

theorem exists_fraction_derivation (D : Derivation ℤ R R) :
    ∃ d : Derivation ℤ F F, ∀ a, d (algebraMap R F a) = algebraMap R F (D a) := by
  choose f hf using (fracJet_exists (F := F) D)
  have h : ∀ a, f (algebraMap R F a) = algebraMap R F (D a) :=
    fun a => (hf _).unique (FracJet.from_ring _ _)
  let g : F →+ F := {
    toFun := f
    map_zero' := by simpa using h 0
    map_add' := fun x y => (hf _).unique ((hf x).add (hf y)) }
  refine ⟨Derivation.mk' g.toIntLinearMap ?_, h⟩
  intro x y
  exact (hf _).unique ((hf x).mul (hf y))

end Fraction

section Basis

open MvPolynomial
variable {K : Type*} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]

theorem exists_derivation_on_basis {ι : Type*} {x : ι → K}
    (hx : IsTranscendenceBasis ℚ x) (i : ι) :
    ∃ d : Derivation ℤ K K, d (x i) = 1 := by
  let P := MvPolynomial ι ℚ
  let R := FractionRing P
  let L := IntermediateField.adjoin ℚ (Set.range x)
  have hA : Algebra.IsAlgebraic L K := hx.isAlgebraic_field
  have hG : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp ℚ L K
  have hF : FiniteDimensional L K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨d, hd⟩ := exists_fraction_derivation (F := R)
    (Derivation.restrictScalars ℤ (pderiv i : Derivation ℚ P P))
  let e : R ≃ₐ[ℚ] L := hx.1.aevalEquivField
  let y := algebraMap P R (X i)
  have hy : algebraMap L K (e y) = x i := by
    exact (hx.1.aevalEquivField_algebraMap_apply_coe (X i)).trans (aeval_X _ _)
  have hd' : d y = 1 := by
    rw [show y = algebraMap P R (X i) from rfl, hd]
    change algebraMap P R (pderiv i (X i)) = 1
    rw [pderiv_X_self, map_one]
  let _ : Differential R := ⟨d⟩
  let _ : Differential L := Differential.equiv e.symm.toRingEquiv
  have hL : Differential.deriv (e y) = (1 : L) := by
    change e (d (e.symm (e y))) = 1
    rw [e.symm_apply_apply, hd', map_one]
  let _ : Differential K := Differential.differentialFiniteDimensional L K
  have : DifferentialAlgebra L K := Differential.differentialAlgebraFiniteDimensional
  refine ⟨Differential.deriv, ?_⟩
  rw [← hy, deriv_algebraMap, hL, map_one]

theorem exists_derivation_of_transcendental (x : K) (hx : Transcendental ℚ x) :
    ∃ d : Derivation ℤ K K, d x = 1 := by
  have hs : AlgebraicIndepOn ℚ id ({x} : Set K) := by
    apply (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set K))).mpr
    exact hx
  obtain ⟨s, hxs, h⟩ := exists_isTranscendenceBasis_superset hs
  exact exists_derivation_on_basis h ⟨x, hxs rfl⟩

theorem isAlgebraic_of_deriv_eq_zero (x : K) (h : ∀ d : Derivation ℤ K K, d x = 0) :
    IsAlgebraic ℚ x := by
  by_contra hx
  obtain ⟨d, hd⟩ := exists_derivation_of_transcendental x hx
  exact zero_ne_one ((h d).symm.trans hd)

end Basis

section CrossRatio

variable {K L : Type*} [Field K] [Field L]

/-- The four linear factors have identical total logarithmic derivative in the
numerator and denominator.  This calculation also covers zero factors. -/
theorem crossRatio_deriv_eq_zero_of_map (D : Derivation ℤ K K)
    (f : K →+* L) (a b c d : K) (p q r : L)
    (ha : f (D a) = p + q*f a + r*f a^2)
    (hb : f (D b) = p + q*f b + r*f b^2)
    (hc : f (D c) = p + q*f c + r*f c^2)
    (hd : f (D d) = p + q*f d + r*f d^2) :
    D (crossRatio a b c d) = 0 := by
  rw [crossRatio, Derivation.leibniz_div, smul_eq_mul]
  apply mul_eq_zero_of_right
  apply f.injective
  simp only [Derivation.leibniz, smul_eq_mul, map_sub, map_zero,
    map_mul, map_add, ha, hb, hc, hd]
  ring

variable [CharZero K] [Algebra.EssFiniteType ℚ K]

theorem crossRatio_isAlgebraic_of_map (f : K →+* L) (S : Set K)
    (h : ∀ D : Derivation ℤ K K, ∃ p q r : L, ∀ x ∈ S, f (D x) = p + q*f x + r*f x^2)
    {a b c d : K} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    IsAlgebraic ℚ (crossRatio a b c d) := by
  apply isAlgebraic_of_deriv_eq_zero
  intro D
  obtain ⟨p,q,r,hD⟩ := h D
  exact crossRatio_deriv_eq_zero_of_map D f a b c d p q r
    (hD a ha) (hD b hb) (hD c hc) (hD d hd)

theorem crossRatio_isAlgebraic (S : Set K)
    (h : ∀ D : Derivation ℤ K K, ∃ p q r : K, ∀ x ∈ S, D x = p + q*x + r*x^2)
    {a b c d : K} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    IsAlgebraic ℚ (crossRatio a b c d) :=
  crossRatio_isAlgebraic_of_map (RingHom.id K) S h ha hb hc hd

end CrossRatio
end Lift30
