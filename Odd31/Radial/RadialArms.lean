/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Radial.RadialReduce
public import Odd31.Even.EvenAsym

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Radial

/-! A signed radial profile distinguishes the two scales of every
configuration of the form {0} ∪ S ∪ (-t)S with no opposite rays in S. -/

open ShortAsym

variable {S P : Finset ℂ} {t a : ℝ} {x y : ℂ}

theorem area_smul (P : Finset ℂ) (x : ℂ) (a : ℝ) :
    area P 0 (a • x) = a^4 * area P 0 x := by
  simp only [area,sub_zero,det_smul_left,mul_pow,Finset.mul_sum]

theorem Agree.smul (h : Agree P 0 x y) (a : ℝ) : Agree P 0 (a • x) (a • y) := by
  constructor
  · ext b
    simp only [ratios,Set.mem_ofPred_eq,sub_zero,add_zero,smul_smul,h.scale]
  rw [area_smul,area_smul,h.2]

theorem Agree.unscale (h : Agree P 0 (a • x) (a • y)) (ha : a ≠ 0) : Agree P 0 x y := by
  simpa only [inv_smul_smul₀ ha] using h.smul a⁻¹

theorem no_reverse (h : NoOpp S) (ht : 1<t) (hx : x∈S) (hy : y∈S) :
    ¬Agree (arms t S) 0 x ((-t) • y) := by
  intro he
  have ht' := zero_lt_one.trans ht
  let B := S.filter fun u => ∃ c : ℝ, 0 < c ∧ u = c • y
  have hb : y ∈ B := mem_filter.mpr ⟨hy,1,one_pos,(one_smul ℝ y).symm⟩
  obtain ⟨u,hu,hm⟩ := B.exists_max_image (fun u => ‖u‖) ⟨_,hb⟩
  obtain ⟨hu,c,hc,rfl⟩ := mem_filter.mp hu
  have ha : c • x ∈ S := by
    apply h.positive_mem ht' hx hc
    rw [he.scale,smul_comm]
    exact mem_arms.mpr (Or.inr (Or.inr ⟨_,hu,rfl⟩))
  have hv : (-t) • (c • x) ∈ arms t S := mem_arms.mpr (Or.inr (Or.inr ⟨_,ha,rfl⟩))
  rw [smul_smul,he.scale,smul_smul,show -t*c * -t=t*t*c by ring] at hv
  have hv' : 0<t*t*c := by positivity
  have hh : (t*t*c) • y ∈ B := mem_filter.mpr ⟨h.positive_mem ht' hy hv' hv,_,hv',rfl⟩
  have hl := hm _ hh
  rw [mul_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos ht' ht')] at hl
  have hn : c • y ≠ 0 := fun eq => h.zero (eq ▸ hu)
  exact (lt_mul_of_one_lt_left (norm_pos_iff.mpr hn) (one_lt_mul_of_lt_of_le ht ht.le)).not_ge hl

theorem arm_area (h : NoOpp S) (ht : 0<t) (x : ℂ) :
    area (arms t S) 0 x = (1+t^4) * area S 0 x := by
  simp only [area,sub_zero,arms]
  rw [sum_insert (h.out ht),sum_union (h.disjoint ht),
    sum_image (smul_right_injective ℂ (neg_ne_zero.mpr ht.ne')).injOn]
  have hz : det x 0 = 0 := by simp [det]
  simp only [det_smul_right,hz,zero_pow (by decide : 4≠0),zero_add,
    mul_pow,Even.neg_pow (by decide : Even 4),←Finset.mul_sum,add_mul,one_mul]

theorem arm_reduce (h : NoOpp S) (ht : 1<t)
    (hr : ∀ x ∈ S, ∀ y ∈ S, area S 0 x = area S 0 y →
        pointOrbit (arms t S) x = pointOrbit (arms t S) y) : Separates (arms t S) := by
  have hp := zero_lt_one.trans ht
  have hh (x : ℂ) (hx : x∈S) (y : ℂ) (hy : y∈S)
      (he : Agree (arms t S) 0 x y) :
      pointOrbit (arms t S) x = pointOrbit (arms t S) y := by
    apply hr x hx y hy
    have hu := he.2
    rw [arm_area h hp,arm_area h hp] at hu
    exact mul_left_cancel₀ (by positivity : (1:ℝ)+t^4≠0) hu
  apply reduce (Q := S ∪ S.image (fun x => (-t) • x)) (h.balanced hp)
  · exact fun x hx hn => ⟨x,(mem_insert.mp hx).resolve_left hn,rfl⟩
  intro x hx y hy he
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact hh x hx y hy he
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact (no_reverse h ht hx hu he).elim
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact (no_reverse h ht hy hu he.symm).elim
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have hn := neg_ne_zero.mpr hp.ne'
  exact (h.orbit_scale hp hn).mpr (hh _ hu _ hv (he.unscale hn))

end Radial

end Directions.Critical
