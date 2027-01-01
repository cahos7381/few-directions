/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Metrics.LCMWindow

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Forward and backward coordinates of finite digit strings. -/

namespace ComplexGap

namespace LocalSize

variable {K : Type*} [Field K] [NumberField K] {φ : Emb K} {r : K} {x y b c : ℂ}
  {i H n : ℕ}

def radius (H n : ℕ) : ℝ := (n:ℝ)*H

theorem term (φ : Emb K) (r : K) (hi : i<H) (n : ℕ) :
    Window φ r (H:ℝ) ((i:ℂ)/(φ r)^n) := by
  refine ⟨(i:K)*(r⁻¹)^n,?_,?_,?_⟩
  · rw [map_mul,map_natCast,map_pow,map_inv₀,inv_pow,div_eq_mul_inv]
  · exact Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _) (Subalgebra.pow_mem _
      (Algebra.subset_adjoin (Set.mem_singleton r⁻¹)) n)
  intro σ hs
  rw [map_mul,map_natCast,map_pow,map_inv₀,norm_mul,Complex.norm_natCast,norm_pow,norm_inv]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ hs))).trans (by exact_mod_cast hi.le)

theorem digits_lift (hr : r≠0) (hx : x∈digits H (φ r) n) :
    Window φ r (radius H n) (x/(φ r)^n) ∧
    ∃ t : K, φ t=x ∧ t ∈ Algebra.adjoin ℤ ({r} : Set K) ∧
      ∀ σ : Emb K, ‖σ r‖≤1 → ‖σ t‖ ≤ radius H n := by
  induction n generalizing x with
  | zero =>
    have he : x=0 := mem_singleton.mp hx
    subst x
    rw [zero_div]
    refine ⟨Window.zero _ _ (by simp [radius]),0,map_zero _,Subalgebra.zero_mem _,?_⟩
    simp [radius]
  | succ n ih =>
    obtain ⟨i,hi,y,hy,rfl⟩ := digit_mem.mp hx
    obtain ⟨hw,t,ht,hm,hs⟩ := ih hy
    have he : radius H (n+1) = (H:ℝ) + radius H n := by unfold radius;push_cast;ring
    rw [he]
    refine ⟨?_,(i:K)+r*t,?_,?_,?_⟩
    · have hn := (map_ne_zero φ).mpr hr
      rw [add_div,pow_succ',mul_div_mul_left _ _ hn]
      rw [←pow_succ']
      exact (term _ _ hi (n+1)).add hw
    · rw [map_add,map_mul,map_natCast,ht]
    · exact Subalgebra.add_mem _ (Subalgebra.natCast_mem _ _) (Subalgebra.mul_mem _
        (Algebra.subset_adjoin (Set.mem_singleton r)) hm)
    intro σ hσ
    rw [map_add,map_natCast,map_mul]
    apply (norm_add_le ..).trans
    rw [Complex.norm_natCast,norm_mul]
    exact add_le_add (by exact_mod_cast hi.le)
      ((mul_le_of_le_one_left (norm_nonneg _) hσ).trans (hs σ hσ))

theorem offsets_lift (hr : r≠0) (hb : b∈offsets (φ r) H n) :
    Window φ r (radius H n) b ∧
    ∃ t : K, φ t=(φ r)^n*b ∧ t ∈ Algebra.adjoin ℤ ({r} : Set K) ∧
      ∀ σ : Emb K, ‖σ r‖≤1 → ‖σ t‖ ≤ radius H n := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  have hn := (map_ne_zero φ).mpr hr
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hn)]
  exact digits_lift hr hx

theorem control (hr : r≠0) (hb : b∈offsets (φ r) H n) (hc : c∈offsets (φ r) H n)
    (hx : Window φ r (radius H n) ((φ r)^n*x)) :
    Window φ r (3*radius H n) (x+b-c) := by
  rw [show 3*radius H n=radius H n+radius H n+radius H n by ring]
  exact ((hx.contract hr).add (offsets_lift hr hb).1).sub (offsets_lift hr hc).1

end LocalSize

end ComplexGap

end Directions.Critical
