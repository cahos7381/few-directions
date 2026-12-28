module

public import Directions.Reduction.VistaSeparation

/-!
# The signed logarithmic potential identity at every sample
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Vista

open scoped Classical
open Wiring Jet Polynomial
variable {P A : Finset ℂ} {x y z p q a b t u v : ℂ} {n m k h : ℕ}
  {W : ℂ → ℝ[X]} {Z F G : ℂ[X]}
variable {Q R : ℝ[X][X]}


theorem real_pos (hz : z.im ≠ 0) (hx : x.re ≠ 0) (d : ℝ) :
    0 < chord (eye z x) d :=
  chord_pos (fun he => eye_im hz hx (by rw [he,ofReal_im]))

theorem root_ne (hp : Regular P) (hq : Table P Q)
    (h : ∀ x ∈ P, x.re ≠ 0) (hx : x ∈ P) (hz : z.im ≠ 0) :
    ((markedRoots P Q z).map (distTo (eye z x))).prod ≠ 0 := by
  intro he
  have hh := chordal hp hq h hx z
  rw [he,mul_zero,zero_mul] at hh
  exact (mul_pos (pow_pos (rho_pos (h _ hx) z) 2)
    (pow_pos (prod_pos fun d _ => real_pos hz (h _ hx) d) 2)).ne' hh.symm

theorem log_identity (hp : Regular P) (hq : Table P Q)
    (h : ∀ x ∈ P, x.re ≠ 0) (hx : x ∈ P) (hz : z.im ≠ 0) :
    Real.log (scaleFactor P Q z) +
      ((markedRoots P Q z).map (fun w => Real.log (distTo (eye z x) w))).sum +
      2*(∑ y ∈ P.erase x, Real.log (chord (eye z x) (eye z y))) -
      2*(∑ d ∈ slopeSet P, Real.log (chord (eye z x) d)) =
    2*Real.log (rho z x) := by
  have hs := scale_pos hp hq ⟨x,hx⟩ h hz
  have hr := root_ne hp hq h hx hz
  have he (a) (ha : a ∈ (markedRoots P Q z).map (distTo (eye z x))) : a ≠ 0 :=
    fun e => hr (Multiset.prod_eq_zero_iff.mpr (e ▸ ha))
  have hi (y) (hy : y ∈ P.erase x) : chord (eye z x) (eye z y) ≠ 0 :=
    (chord_pos (fun e => (mem_erase.mp hy).1 (eye_inj hp hz h (mem_erase.mp hy).2 hx e.symm))).ne'
  have hd (d) (_ : d ∈ slopeSet P) : chord (eye z x) d ≠ 0 := (real_pos hz (h _ hx) d).ne'
  have hh := congrArg Real.log (chordal hp hq h hx z)
  rw [Real.log_mul (mul_ne_zero hs.ne' hr) (pow_ne_zero _ (prod_ne_zero_iff.mpr hi)),
    Real.log_mul hs.ne' hr,Real.log_multiset_prod he,Multiset.map_map,Real.log_pow,Real.log_prod hi,
    Real.log_mul (pow_ne_zero _ (rho_pos (h _ hx) z).ne') (pow_ne_zero _ (prod_ne_zero_iff.mpr hd)),
    Real.log_pow,Real.log_pow,Real.log_prod hd] at hh
  simp only [Function.comp_def,Nat.cast_ofNat] at hh
  linarith

end Vista

end Directions
