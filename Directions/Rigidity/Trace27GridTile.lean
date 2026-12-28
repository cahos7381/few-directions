module

public import Directions.Rigidity.Trace27GridStrip

/-!
# Offset averages on a square covered by n by n cells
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


def sample (f : ℂ → ℝ) (h x y : ℝ) : Mesh :=
  fun i j => f ⟨x+i*h, y+j*h⟩

theorem sample_continuous (hf : Continuous f) (n : ℕ) (h : ℝ) :
    Continuous (Function.uncurry (fun x y => box n n (sample f h x y))) := by
  simp only [box,sample,Complex.mk_eq_add_mul_I]
  fun_prop

theorem rows_integral (hf : Continuous f) (n : ℕ) (a h x : ℝ) :
    (∑ i ∈ range n, ∫ y in a..a+n*h, f ⟨x+i*h,y⟩) =
      ∫ y in a..a+h, box n n (sample f h x y) := by
  have hc (i : ℕ) : Continuous (fun y => f ⟨x+i*h,y⟩) := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hi (i : ℕ) (_ : i ∈ range n) :
      IntervalIntegrable (fun y => ∑ j ∈ range n, f ⟨x+i*h,y+j*h⟩) volume a (a+h) := by
    apply Continuous.intervalIntegrable
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  unfold box sample
  rw [intervalIntegral.integral_finsetSum hi]
  exact sum_congr rfl fun i _ => strip_sum (hc i) n a h

theorem tile_integral (hf : Continuous f) (n : ℕ) (a h : ℝ) :
    (∫ x in a..a+n*h, ∫ y in a..a+n*h, f ⟨x,y⟩) =
      ∫ x in a..a+h, ∫ y in a..a+h, box n n (sample f h x y) := by
  have hc : Continuous (Function.uncurry (fun x y => f ⟨x,y⟩)) :=
    hf.comp equivRealProdCLM.symm.continuous
  rw [strip_sum (iterated_cont hc a (a+n*h)) n a h]
  exact intervalIntegral.integral_congr fun x _ => rows_integral hf n a h x

theorem square_tiles (hf : Continuous f) (hR : 0 < R) (hs : n*h = 2*R) :
    (∫ z in Q R, f z) =
      ∫ x in (-R)..(-R+h), ∫ y in (-R)..(-R+h), box n n (sample f h x y) := by
  have ht := tile_integral hf n (-R) h
  rw [show -R+n*h=R by linarith] at ht
  exact (square_iterated hf hR).trans ht

theorem square_upper (hf : Continuous f) (hR : 0 < R) (hh : 0 < h) (hs : n*h = 2*R)
    (hp : ∀ x ∈ Set.Icc (-R) (-R+h), ∀ y ∈ Set.Icc (-R) (-R+h),
      box n n (sample f h x y) ≤ C) :
    (∫ z in Q R, f z) ≤ C*h^2 := by
  rw [square_tiles hf hR hs]
  have hc := sample_continuous hf n h
  have hr : -R ≤ -R+h := by linarith
  have hc' := iterated_cont hc (-R) (-R+h)
  apply le_trans _ (show (∫ _ in (-R)..(-R+h), ∫ _ in (-R)..(-R+h), C) ≤ C*h^2 by
    rw [intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
    exact le_of_eq (by ring))
  apply intervalIntegral.integral_mono_on hr (hc'.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)
  intro x hx
  have hy : Continuous (fun y => box n n (sample f h x y)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_mono_on hr (hy.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (hp x hx)

end Wolff.Lattice

end Directions
