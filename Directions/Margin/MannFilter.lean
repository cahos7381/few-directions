module

public import Directions.Margin.MannPowers

/-!
# An elementary Fourier filter for one prime component
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mann

open scoped Classical Pointwise
variable {ι α β : Type*} {S T : Finset ι} {x y z a b c u v : ℂ}
  {f g : ι → ℂ} {h n m p q k r s t j L K : ℕ}

theorem ortho (hx : x^p=1) (hy : y^p=1) (hy₀ : y≠0) :
    ∑ j ∈ range p, (x/y)^j = if x=y then (p:ℂ) else 0 := by
  by_cases he : x=y
  · simp [he,hy₀]
  rw [ite_eq_right he]
  apply mul_right_cancel₀ (sub_ne_zero.mpr (show x/y ≠ 1 from
    fun h => he ((div_eq_one_iff_eq hy₀).mp h)))
  rw [geom_sum_mul,div_pow,hx,hy,div_one,sub_self,zero_mul]

def band (S : Finset ι) (f : ι → ℂ) (a : ι → ℚ) (k j : ℕ) :=
  ∑ i ∈ S, (a i:ℂ) * (f i)^(j*k+1)

theorem filter_band (a : ι → ℚ) (hp : 0<p) (hk : 0<k)
    (hf : ∀ i ∈ S, f i ∈ roots (p*k)) (hx : x ∈ roots p) :
    ∑ j ∈ range p, (x⁻¹)^j * band S f a k j =
      (p:ℂ) * ∑ i ∈ S with (f i)^k=x, (a i:ℂ)*f i := by
  unfold band
  simp only [mul_sum]
  rw [sum_comm,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  have hz : (f i ^ k)^p=1 := by
    rw [←pow_mul,mul_comm k p]
    exact (mem_roots (Nat.mul_pos hp hk)).mp (hf i hi)
  calc
    _ = ((a i:ℂ) * f i) * ∑ j ∈ range p, (f i^k/x)^j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [div_eq_mul_inv,mul_pow,pow_succ,←pow_mul,mul_comm k j]
      ring
    _ = _ := by
      rw [ortho hz ((mem_roots hp).mp hx) (unit_ne (roots_unit hp hx))]
      split <;> ring

end Mann

end Directions
