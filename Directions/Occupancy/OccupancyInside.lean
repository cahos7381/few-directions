module

public import Directions.Occupancy.OccupancySides

/-!
# Interior observers see both sides of every line
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

theorem linear (u : ℂ) : IsLinearMap ℝ (det u) := by
  constructor
  · intro x y
    simp only [det,add_re,add_im]
    ring
  intro r y
  simp only [det,smul_re,smul_im,smul_eq_mul]
  ring

theorem turn_formula (x a b : ℂ) :
    turn x a b = det (a-x) b - det (a-x) x := by
  simp only [turn,det,sub_re,sub_im]
  ring

theorem higher (hi : x ∈ interior (convexHull ℝ (V : Set ℂ))) (hu : u ≠ 0) :
    ∃ b ∈ V, det u x < det u b := by
  by_contra! h
  have hs : convexHull ℝ (V : Set ℂ) ⊆ {y | det u y ≤ det u x} :=
    convexHull_min (fun b hb => h b hb) (convex_halfSpace_le (linear u) _)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let r := ε / (2 * ‖u‖)
  have hn := norm_pos_iff.mpr hu
  have hr : 0 < r := by unfold r; positivity
  have hm : x + r • (I * u) ∈ Metric.ball x ε := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le,
      norm_mul,norm_I,one_mul]
    unfold r
    field_simp
    linarith
  have hk : det u (x + r • (I * u)) ≤ det u x := hs (he hm)
  rw [(linear u).map_add,(linear u).map_smul,smul_eq_mul] at hk
  have hh : det u (I * u) = normSq u := by
    rw [det,I_mul_re,I_mul_im,normSq_apply]
    ring
  rw [hh] at hk
  linarith [mul_pos hr (normSq_pos.mpr hu)]

theorem cuts_of_inner (hi : x ∈ interior (convexHull ℝ (V : Set ℂ))) (ha : x ≠ a) :
    cuts V x a := by
  have h := sub_ne_zero.mpr ha.symm
  obtain ⟨b,hb,he⟩ := higher hi (neg_ne_zero.mpr h)
  obtain ⟨c,hc,hf⟩ := higher hi h
  refine ⟨⟨b,hb,?_⟩,c,hc,?_⟩
  · rw [turn_formula]
    simp only [det,neg_re,neg_im] at he ⊢
    linarith
  rw [turn_formula]
  exact sub_pos.mpr hf

theorem inner_supports (hi : x ∈ interior (convexHull ℝ (V : Set ℂ))) :
    supports V x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨_,hne,hc⟩ := mem_supports.mp ha
  exact hc (cuts_of_inner hi hne)

end Occupancy
end Directions
