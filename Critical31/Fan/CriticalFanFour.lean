/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Fan.CriticalFanGaps
public import Critical31.Geometry.CriticalFourFree
public import Critical31.Fan.FanRadii

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! From four consecutive singleton entries of a fan to the geometric classification. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

namespace OrderedFan

variable (C : OrderedFan P) {l j' k' : ℤ}

structure Alone (i : ℤ) (p : ℂ) : Prop where
  on_ray : ∃ a : ℝ, 0 < a ∧ p = a • C.e i
  single : SingleAt P 0 p

theorem alone_of_one (i : ℤ) (ha : a ∈ radii P (C.e i))
    (hc : (radii P (C.e i)).card = 1) : C.Alone i (a • C.e i) := by
  have hp := radii_pos (C.ne _) ha
  refine ⟨⟨a,hp,rfl⟩,?_⟩
  rw [SingleAt,sub_zero,rayPts_pos_smul _ _ _ hp]
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · exact singleton_subset_iff.mpr (mem_rayPts.mpr
      ⟨radii_mem (C.ne _) ha,a,hp,(zero_add _).symm⟩)
  rw [←radii_card _ (C.ne _),hc,card_singleton]

theorem alone_det {i j : ℤ} (hp : C.Alone i p) (hq : C.Alone j q) (hl : i < j)
    (hu : j < i+C.s) : 0 < det p q := by
  obtain ⟨a,ha,rfl⟩ := hp.on_ray
  obtain ⟨b,hb,rfl⟩ := hq.on_ray
  rw [det_smul_left,det_smul_right]
  exact mul_pos ha (mul_pos hb (C.order _ _ hl hu))

theorem empty_pair (i : ℤ) (hp : C.Alone i p) (hq : C.Alone (i+1) q) :
    EmptyCone P 0 p q := by
  obtain ⟨a,ha,rfl⟩ := hp.on_ray
  obtain ⟨b,hb,rfl⟩ := hq.on_ray
  intro z hz x y hx hy he
  rw [sub_zero,sub_zero,sub_zero] at he
  apply C.no_between i hz
  · rw [he,smul_smul,smul_smul,det_add_right,det_smul_right,det_smul_right,
      det_self,mul_zero,zero_add]
    exact mul_pos (mul_pos hy hb) (C.next_det _)
  rw [he,smul_smul,smul_smul,det_add_left,det_smul_left,det_smul_left,
    det_self,mul_zero,add_zero]
  exact mul_pos (mul_pos hx ha) (C.next_det _)

theorem four_points (i : ℤ) (hs : 3 ≤ C.s) (hp : C.Alone i p) (hq : C.Alone (i+1) q)
    (hu : C.Alone (i+2) u) (hv : C.Alone (i+3) v)
    (h₁ : Directions.turn p q u = 0) (h₂ : Directions.turn q u v = 0) :
    FourOnLine P 0 p q u v :=
  four_from_dets hp.single hq.single hu.single hv.single
    (C.empty_pair i hp hq) (C.empty_pair (i+1) hq (by rw [show i+1+1=i+2 by omega];exact hu))
    (C.empty_pair (i+2) hu (by rw [show i+2+1=i+3 by omega];exact hv))
    (C.alone_det hp hq (by omega) (by omega)) (C.alone_det hq hu (by omega) (by omega))
    (C.alone_det hu hv (by omega) (by omega)) (C.alone_det hp hu (by omega) (by omega))
    (C.alone_det hq hv (by omega) (by omega)) h₁ h₂

end OrderedFan

namespace ScaledFan

variable (C : ScaledFan P)

theorem alone (ht : C.T = 1) (i : ℤ) (hi : (C.A i).card = 1) :
    C.toOrderedFan.Alone i (C.p i) := by
  refine ⟨⟨_,C.mpos i,rfl⟩,?_⟩
  rw [SingleAt,sub_zero]
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · have hm : 1 ∈ radii P (C.p i) := by rw [C.actual ht];exact C.A_one i
    have hx := radii_mem (C.p_ne i) hm
    rw [one_smul] at hx
    exact singleton_subset_iff.mpr (mem_rayPts.mpr ⟨hx,1,zero_lt_one,by simp⟩)
  rw [←radii_card _ (C.p_ne i),C.actual ht,hi,card_singleton]

theorem four_points (h : Critical P) (ht : C.T = 1) (hs : 3 ≤ C.s) (i : ℤ)
    (ha : (C.A i).card = 1) (hb : (C.A (i+1)).card = 1)
    (hc : (C.A (i+2)).card = 1) (hd : (C.A (i+3)).card = 1)
    (h₁ : Directions.turn (C.p i) (C.p (i+1)) (C.p (i+2)) = 0)
    (h₂ : Directions.turn (C.p (i+1)) (C.p (i+2)) (C.p (i+3)) = 0) :
    Tricolumnar P :=
  h.four_on_line C.bal (C.toOrderedFan.four_points i hs
    (C.alone ht _ ha) (C.alone ht _ hb) (C.alone ht _ hc) (C.alone ht _ hd) h₁ h₂)

end ScaledFan

end Directions.Critical
