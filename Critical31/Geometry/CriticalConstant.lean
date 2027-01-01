/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalEllipse
public import Critical31.Fan.FanEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A symmetric singleton fan with a constant recurrence yields a regular polygon. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

namespace ScaledFan

variable (C : ScaledFan P)

theorem covers_single (ht : C.T=1) (hd : ∀ i : ℤ, C.indexed.d i = 1)
    (hz : z ∈ P.erase 0) : ∃ i : ℤ, z = C.p i := by
  obtain ⟨hn,hz⟩ := mem_erase.mp hz
  obtain ⟨i,a,ha,he⟩ := C.cover z hz hn
  have hm : 1 ∈ radii P (C.p i) := by rw [C.actual ht];exact C.A_one _
  have hx := radii_mem (C.p_ne i) hm
  rw [one_smul] at hx
  have hs : C.p i ∈ rayPts P 0 (C.e i) :=
    mem_rayPts.mpr ⟨hx,_,C.mpos i,by rw [zero_add];rfl⟩
  have hs' : z ∈ rayPts P 0 (C.e i) :=
    mem_rayPts.mpr ⟨hz,_,radii_pos (C.ne _) ha,by rw [zero_add];exact he⟩
  refine ⟨i,?_⟩
  by_contra hh
  have hc := one_lt_card.mpr ⟨z,hs',C.p i,hs,hh⟩
  rw [←radii_card _ (C.ne _),←C.d_eq,hd] at hc
  exact hc.false

theorem constant_general (ht : C.T=1) (hd : ∀ i : ℤ, C.indexed.d i = 1)
    (ha : ∃ a : ℝ, 0 < a ∧ ∀ i : ℤ, C.p (i+2) = a • C.p (i+1) - C.p i) :
    General (P.erase 0) := by
  obtain ⟨a,ha,hr⟩ := ha
  have hs := C.two
  have h₁ := C.p_order (show (0:ℤ)<1 by decide) (by omega)
  apply ellipse_general (b:=(det (C.p 0) (C.p 1))^2) ha (C.indexed.constant_small hr) h₁.ne'
  intro z hz
  obtain ⟨i,rfl⟩ := C.covers_single ht hd hz
  exact C.indexed.constant_ellipse hr i

theorem constant_polygon (h : Critical P) (ht : C.T=1) (hd : ∀ i : ℤ, C.indexed.d i = 1)
    (ha : ∃ a : ℝ, 0 < a ∧ ∀ i : ℤ, C.p (i+2) = a • C.p (i+1) - C.p i) :
    PolygonWithCenter P :=
  h.polygon_of_erase C.bal (C.constant_general ht hd ha)

end ScaledFan

end Directions.Critical
