module

public import Directions.Occupancy.Cycles

/-!
# The full orbit formula at the low end of the direction spectrum

Every rotation c has 2h/orderOf(c) cycles of length orderOf(c). A reflection
exchanges the two polygons, so has h cycles of length two. The resulting finite
sum counts the affine classes of all configurations with the specified size
and direction count.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Symmetry

variable {h n t : ℕ} {c z : ℂ}

theorem iterate_rotate (hc : c ≠ 0) (k : ℕ) (z : ℂ) :
    (⇑(rotation c))^[k] z = c ^ k * z := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ k ih => rw [Function.iterate_succ_apply', rotation_apply hc, ih, pow_succ', mul_assoc]

theorem rotation_uniform (ho : Odd h) (hc : c ∈ roots h) :
    Cycles.Uniform (rim h) (rotation c) (orderOf c) := by
  have hn := unit_ne (roots_unit ho.pos hc)
  have hd := orderOf_dvd_of_pow_eq_one ((mem_roots ho.pos).mp hc)
  refine ⟨Nat.pos_of_dvd_of_pos hd ho.pos, (rotation c).injective,
    (fun _ => root_rotation ho.pos hc), ?_, ?_⟩
  · intro z _
    change (⇑(rotation c))^[orderOf c] z = z
    rw [iterate_rotate hn, pow_orderOf_eq_one, one_mul]
  · intro z hz i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    dsimp only at he
    rw [iterate_rotate hn, iterate_rotate hn] at he
    exact (pow_injOn_Iio_orderOf (x := c)) hi' hj'
      (mul_right_cancel₀ (unit_ne (rim_unit ho.pos hz)) he)

theorem reflection_no_fixed (ho : Odd h) (hc : c ∈ layer h I) (hz : z ∈ rim h) :
    reflection c z ≠ z := by
  intro he
  rw [reflection_apply (unit_ne (layer_unit ho.pos norm_I hc))] at he
  have hu := unit_conj (rim_unit ho.pos hz)
  have ha : c = z ^ 2 := by
    calc
      c = c * (z * conj z) := by rw [hu, mul_one]
      _ = z * (c * conj z) := by ring
      _ = z ^ 2 := by rw [he, sq]
  have hb := (mem_layer ho.pos I_ne_zero).mp hc
  rw [ha, ← pow_mul, mul_comm 2 h, pow_mul] at hb
  rcases (mem_rim ho.pos).mp hz with hx | hx
  · rw [hx, one_pow] at hb
    exact rot_ne_one ho hb.symm
  · rw [hx, rot_sq ho] at hb
    exact rot_ne_neg_one ho hb.symm

theorem reflection_uniform (ho : Odd h) (hc : c ∈ layer h I) :
    Cycles.Uniform (rim h) (reflection c) 2 := by
  have hu := layer_unit ho.pos norm_I hc
  have hn := unit_ne hu
  refine ⟨by decide, (reflection c).injective, (fun _ => layer_reflection ho.pos hc), ?_, ?_⟩
  · intro z _
    change reflection c (reflection c z) = z
    rw [reflection_apply hn, reflection_apply hn, map_mul, conj_conj, ← mul_assoc, unit_conj hu, one_mul]
  · intro z hz i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hf := reflection_no_fixed ho hc hz
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rfl
    · exact (hf he.symm).elim
    · exact (hf he).elim
    · rfl

def rotationSum (h t : ℕ) : ℕ :=
  ∑ c ∈ roots h, Cycles.count (2 * h) t (orderOf c)

theorem fixed_total (ho : Odd h) (t : ℕ) :
    ∑ F ∈ motions h, (fixedSets h t F).card =
    rotationSum h t + h * Cycles.count (2 * h) t 2 := by
  classical
  rw [motions, sum_union (disjoint_images ho), sum_image (rotation_inj ho.pos),
    sum_image (reflection_inj ho.pos)]
  congr 1
  · refine sum_congr rfl fun c hc => ?_
    simpa only [fixedSets, card_rim ho.pos ho] using (rotation_uniform ho hc).fixed_count t
  · refine Eq.trans (b := (layer h I).card * Cycles.count (2 * h) t 2) ?_
      (by rw [card_layer ho.pos I_ne_zero])
    apply sum_const_nat
    intro c hc
    simpa only [fixedSets, card_rim ho.pos ho] using (reflection_uniform ho hc).fixed_count t

end Symmetry

open Symmetry

/-- A complete count for every allowed 3h. The formula is integral by the proof. -/
theorem count_shapes {n h t : ℕ} (hn : threshold ≤ n) (ho : Odd h)
    (hm : 4 * (3 * h) < 7 * (n-1)) (ht : t + n = 2 * h + 1) :
    (shapes n (3 * h)).Finite ∧ (shapes n (3 * h)).ncard * (2 * h) =
      rotationSum h t + h * Cycles.count (2 * h) t 2 := by
  classical
  have := threshold_ge
  rw [shapes_eq hn ho hm ht, Set.ncard_coe_finset,
    burnside (by omega) ho (by omega), fixed_total ho]
  exact ⟨finite_toSet _, rfl⟩

end Directions
