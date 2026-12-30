module

public import Lift30.Flows.CrossRatio
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# A horizontal conjugate gives an affine clock

For a clock perturbation with zero horizontal component the second
coefficient vanishes on a single non-collinear triangle. This makes
the entire projective clock field pointwise fixed. Repeated entries in
the cross-ratio do not require separate cases.
-/

@[expose] public section
open Lift30
namespace Directions.BandGap.Lift

variable {K F I J : Type*} [Field K] [Field F]

theorem triangle_quadratic_zero {u v w x y z a b c : F} (hu : u ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z)
    (hs : u + v + w = 0) (ht : u*x + v*y + w*z = 0)
    (hp : u*(a+b*x+c*x^2) + v*(a+b*y+c*y^2) + w*(a+b*z+c*z^2) = 0) :
    c = 0 := by
  have hh : c*(u*(x-y)*(x-z)) = 0 := by
    linear_combination hp + (c*y*z-a)*hs - (b+c*(y+z))*ht
  exact (mul_eq_zero_iff_right (mul_ne_zero (mul_ne_zero hu (sub_ne_zero.mpr hxy))
    (sub_ne_zero.mpr hxz))).mp hh

theorem triangle_affine {v u Z : I → F} {t d : J → F} {E : I → I → J → Prop}
    (h : ∀ i j k, E i j k → u i - u j = (v i - v j) * t k)
    (hZ : ∀ i j k, E i j k → Z i - Z j = (v i - v j) * d k)
    {i j l : I} {r s m : J} (hr : E i j r) (hs : E j l s) (hm : E l i m)
    (hv : v i ≠ v j) (hrs : t r ≠ t s) (hrm : t r ≠ t m) (hd : d r ≠ d s)
    (hp : ∃ a b c : F, ∀ k, d k = a + b*t k + c*(t k)^2) :
    ∃ a b : F, b ≠ 0 ∧ ∀ k, d k = a + b*t k := by
  obtain ⟨a,b,c,hp⟩ := hp
  have hc : c = 0 := by
    apply triangle_quadratic_zero (a := a) (b := b) (v := v j-v l) (w := v l-v i)
      (sub_ne_zero.mpr hv) hrs hrm
    · ring
    · rw [← h _ _ _ hr,← h _ _ _ hs,← h _ _ _ hm]
      ring
    rw [← hp,← hp,← hp,← hZ _ _ _ hr,← hZ _ _ _ hs,← hZ _ _ _ hm]
    ring
  simp only [hc,zero_mul,add_zero] at hp
  refine ⟨a,b,?_,hp⟩
  intro h₀
  exact hd (by rw [hp,hp,h₀,zero_mul,zero_mul])

theorem crossRatio_affine (a b : F) (hb : b ≠ 0) (x y z w : F) :
    crossRatio (a+b*x) (a+b*y) (a+b*z) (a+b*w) = crossRatio x y z w := by
  have hs (u v : F) : (a+b*u)-(a+b*v) = b*(u-v) := by ring
  have hm (u v : F) : b*u*(b*v) = b^2*(u*v) := by ring
  simp only [crossRatio,hs,hm]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hb)

def clockValues (Q : J → J → J → J → K) : Set K :=
  {q | ∃ i j k l, Q i j k l = q}

theorem fixed_clock_field {σ ρ : K →+* F} {t d : J → F}
    {Q : J → J → J → J → K} (hgen : Subfield.closure (clockValues Q) = ⊤)
    (hσ : ∀ i j k l, σ (Q i j k l) = crossRatio (d i) (d j) (d k) (d l))
    (hρ : ∀ i j k l, ρ (Q i j k l) = crossRatio (t i) (t j) (t k) (t l))
    (haff : ∃ a b : F, b ≠ 0 ∧ ∀ k, d k = a+b*t k) : σ = ρ := by
  obtain ⟨a,b,hb,h⟩ := haff
  apply RingHom.eq_of_eqOn_of_field_closure_eq_top hgen
  rintro q ⟨i,j,k,l,rfl⟩
  rw [hσ,hρ,h,h,h,h,crossRatio_affine _ _ hb]

end Directions.BandGap.Lift
