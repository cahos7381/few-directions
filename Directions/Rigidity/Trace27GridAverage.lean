module

public import Directions.Rigidity.Trace27GridOffset

/-!
# Neighbor differences and the integral estimate for meshes that tile the square
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wolff.Lattice

open Filter MeasureTheory
open scoped Classical Topology
variable {n i j : ℕ} {M C B R a b h t x y : ℝ} {u f g : ℂ → ℝ} {z : ℂ}


theorem ray_inside {v : ℂ} (hz : z ∈ Q (R+1)) (hv : ‖v‖ = 1)
    (h₀ : 0 < t) (ht : t ≤ 1) : z+v*t ∈ Q (R+2) := by
  have hw : ‖v*(t:ℂ)‖ ≤ 1 := by
    rw [norm_mul,hv,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h₀]
    exact ht
  constructor
  · rw [Complex.add_re]
    apply (abs_add_le _ _).trans
    linarith only [hz.1,(abs_re_le_norm _).trans hw]
  · rw [Complex.add_im]
    apply (abs_add_le _ _).trans
    linarith only [hz.2,(abs_im_le_norm _).trans hw]

theorem ray_increment (hu : Differentiable ℝ u) {v : ℂ} (hv : ‖v‖ = 1)
    (hm : ∀ z ∈ Q (R+2), |partialAlong u v z| ≤ M)
    (hz : z ∈ Q (R+1)) (hh : 0 < h) (hs : h ≤ 1) :
    |u (z+v*h) - u z| ≤ M*h := by
  obtain ⟨t,ht,he⟩ := mean_ray hu z v hh
  have h₀ := hm _ (ray_inside hz hv ht.1 (ht.2.le.trans hs))
  rw [he,abs_div,abs_of_pos hh] at h₀
  exact (div_le_iff₀ hh).mp h₀

theorem Patch.slope (p : Patch R h x y n) (hu : Differentiable ℝ u) (hm : 0 ≤ M)
    (hx : ∀ z ∈ Q (R+2), |dx u z| ≤ M) (hy : ∀ z ∈ Q (R+2), |dy u z| ≤ M) :
    Slope n (sample u h x y) (M*h) := by
  refine ⟨mul_nonneg hm p.pos.le,?_,?_⟩
  · intro i j hi hj
    have hh := ray_increment hu (v:=1) norm_one hx (p.pin_mem hi.le hj) p.pos p.small
    simpa only [sample_pin,one_mul,pin_right] using hh
  · intro i j hi hj
    have hh := ray_increment hu norm_I hy (p.pin_mem hi hj.le) p.pos p.small
    simpa only [sample_pin,pin_up] using hh

theorem total_bound (hR : 0 < R) (hu : ContDiff ℝ 2 u) (hm : 0 ≤ M)
    (hx : ∀ z ∈ Q (R+2), |dx u z| ≤ M) (hy : ∀ z ∈ Q (R+2), |dy u z| ≤ M)
    (hh : 0 < h) (hs : h ≤ 1) (he : n*h = 2*R)
    (hg : ∀ z ∈ Q (R+2), u z < u (z-h) ∨ u z < u (z+h) ∨
      u z < u (z-I*h) ∨ u z < u (z+I*h)) :
    (∫ z in Q R, localDiff u z h) ≤ 80*R*M*h^2 := by
  have hc : Continuous (fun z => localDiff u z h) := by
    have := hu.continuous
    unfold localDiff gridDiff
    fun_prop
  apply square_upper hc hR hh he
  intro x hx' y hy'
  have p : Patch R h x y n := ⟨hh,hs,he,hx',hy'⟩
  rw [sample_drift]
  apply (grid_bound (p.rise hg) (p.slope (hu.differentiable (by norm_num)) hm hx hy)).trans
  exact le_of_eq (by linear_combination 40 * M * he)

end Wolff.Lattice

end Directions
