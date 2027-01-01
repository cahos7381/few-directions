/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenOrbit
public import Atlas31.Invariant.MomentFraction
public import Atlas31.Assembly.AtlasOver

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Atlas

namespace Marks

/-! A single homogeneous quartic identifies individual point orbits in the
symmetric exceptional configurations. The determinant is taken at the centre. -/

open Complex Moment

def quartic (P : Finset ℂ) (x : ℂ) : ℝ := ∑ y ∈ P, (det x y)^4

variable {q : Spec} {F : PlaneMap} {x y : ℂ}

theorem multiplier_unit (hq : q ∈ specs) (hF : (model q).image F = model q) :
    multiplier F ^ 2 = 1 := by
  have h0 : F 0 = 0 := fixed_origin (balanced_doubled _) hF
  have eq : (∑ z ∈ model q, Moment.row (model q) z) = multiplier F ^ 2 *
      (∑ z ∈ model q, Moment.row (model q) z) := by
    conv_lhs => rw [← hF, sum_image F.injective.injOn]
    simp_rw [row_image h0]
    rw [Finset.mul_sum]
  have he : xUnit.eval q.1 = 1 := by apply Complex.ext <;> simp [V.eval,xUnit]
  have hi : yUnit.eval q.1 = I := by apply Complex.ext <;> simp [V.eval,yUnit]
  have hu := V.in_model (fieldData hq).2.1
  have hv := V.in_model (fieldData hq).2.2.1
  rw [he] at hu
  rw [hi] at hv
  have pos : 0 < ∑ z ∈ model q, Moment.row (model q) z := by
    refine Finset.sum_pos' (fun z _ => sum_nonneg fun w _ => sq_nonneg _) ⟨1,hu,?_⟩
    exact Finset.sum_pos' (fun w _ => sq_nonneg _) ⟨I,hv,by norm_num [det]⟩
  exact mul_right_cancel₀ pos.ne' (eq.symm.trans (one_mul _).symm)

theorem quartic_of_orbit (hq : q ∈ specs)
    (h : pointOrbit (model q) x = pointOrbit (model q) y) :
    quartic (model q) x = quartic (model q) y := by
  obtain ⟨F,hF,rfl⟩ := pointOrbit_eq.mp h
  have h0 : F 0 = 0 := fixed_origin (balanced_doubled _) hF
  have hu : multiplier F ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl,pow_mul,multiplier_unit hq hF,one_pow]
  unfold quartic
  conv_rhs => rw [← hF, sum_image F.injective.injOn]
  exact sum_congr rfl fun y _ => by rw [affine_det h0,mul_pow,hu,one_mul]

def scaled (q : Spec) (v : V) : Z :=
  Z.total (fun u => ((gram q.1 v u).sq q.1).sq q.1) q.2.flatten

theorem scaled_val (hq : q ∈ specs) (hg : q.2.flatten.all scaleOK = true)
    {p : V} (hp : scaleOK p = true) :
    (scaled q p).value q.1 = 328050000000 * quartic (model q) (p.eval q.1) := by
  unfold scaled quartic
  rw [Z.total_val,evenSum hq (fun z => det (p.eval q.1) z ^ 4)
    (by simp [det]) (by intro z; rw [det_neg_right]; ring)]
  rw [← mul_assoc]
  apply sum_scale
  intro x hx
  rw [Z.sq_val,Z.sq_val,gram_val _ hp (List.all_eq_true.mp hg x hx)]
  ring

def distinguished (d : ℕ) (x y : Z) : Bool :=
  apart d (x.a-y.a) (x.b-y.b)

theorem distinguished_sound {d : ℕ} {x y : Z} (h : distinguished d x y = true) :
    x.value d ≠ y.value d := by
  have hn : (x.minus y).value d ≠ 0 := apart_sound h
  rw [Z.sub_val] at hn
  exact sub_ne_zero.mp hn

theorem opposite (q : Spec) (x : ℂ) :
    pointOrbit (model q) x = pointOrbit (model q) (-x) := by
  let F : PlaneMap := (LinearEquiv.neg ℝ).toAffineEquiv
  refine pointOrbit_eq.mpr ⟨F,?_,rfl⟩
  apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ F.injective])
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact neg_doubled hz

end Marks

end Atlas

end Directions.Critical
