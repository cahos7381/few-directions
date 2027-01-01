/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalModelDirections

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Bipencils and exponential crosses are critical. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

theorem pencil_critical (hA : Pos A) (ha : A.Nonempty) :
    Critical (axesModel A {1}) := by
  apply axes_critical (E:=A) hA (by intro x hx; simp_all) ha (singleton_nonempty _)
  · intro x hx y hy
    rw [mem_singleton.mp hy,div_one]
    exact hx
  rw [card_singleton]

theorem Bipencil.critical (h : Bipencil P) : Critical P := by
  obtain ⟨_,_,ha,hA,he⟩ := h
  exact critical_of_image he (pencil_critical hA ha)

def quotientPowers (t : ℝ) (m n : ℕ) :=
  (range (m+n-1)).image fun i : ℕ => t^i/t^(n-1)

theorem quotientPowers_mem (ht : 1 < t) (hx : x ∈ powers t m) (hy : y ∈ powers t n) :
    x/y ∈ quotientPowers t m n := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have hm := mem_range.mp hi
  have hn := mem_range.mp hj
  have hp := (zero_lt_one.trans ht).ne'
  refine mem_image.mpr ⟨i+(n-1-j),mem_range.mpr (by omega),?_⟩
  rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp),←pow_add,
    show i+(n-1-j)+j=i+(n-1) by omega,pow_add]

theorem cross_critical (ht : 1 < t) (hm : 0 < m) (hn : 0 < n) :
    Critical (axesModel (powers t m) (powers t n)) := by
  apply axes_critical (E:=quotientPowers t m n) (Pos.powers ht _) (Pos.powers ht _)
  · exact card_pos.mp ((powers_card ht m).symm ▸ hm)
  · exact card_pos.mp ((powers_card ht n).symm ▸ hn)
  · exact fun _ hx _ hy => quotientPowers_mem ht hx hy
  rw [powers_card ht,powers_card ht]
  have hh : (quotientPowers t m n).card ≤ m+n-1 :=
    card_image_le.trans (card_range _).le
  omega

theorem ExponentialCross.critical (h : ExponentialCross P) : Critical P := by
  obtain ⟨_,_,_,_,ht,hm,hn,he⟩ := h
  exact critical_of_image he (cross_critical ht (by omega) (by omega))

end Directions.Critical
