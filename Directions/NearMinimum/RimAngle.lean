module

public import Directions.NearMinimum.RimSigns
public import Directions.Occupancy.Apex

/-!
# Which winding sequences contain the centre?

Of the generators g = −d in the lower half-plane, the clockwise unit
step through the 2a-th roots is exceptional. Every larger step passes
the negative real half-plane before the midpoint of the sequence.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace EvenRim

open Apex Phase Pentagon

variable {a k : ℕ} {d g : ℂ}

def exceptional (a : ℕ) := -conj (edge (2*a))

theorem pow_im (j i : ℕ) : ((edge j)^i).im = Real.sin (i * angle j) := by
  have he : (i : ℂ) * (2*Real.pi*I / (j : ℂ)) = ((i * angle j : ℝ) : ℂ) * I := by
    unfold angle
    push_cast
    ring
  rw [edge,← exp_natCast_mul,he,exp_ofReal_mul_I_im]

theorem half_angle (ha : 0 < a) : a * angle (2*a) = Real.pi := by
  unfold angle
  push_cast
  field_simp

theorem special_mem (ho : Odd a) (ha : 1 < a) : exceptional a ∈ upper a := by
  have hh := angle_pos (by omega : 0 < 2*a)
  have hh' : angle (2*a) < Real.pi := by
    rw [← half_angle ho.pos]
    exact lt_mul_of_one_lt_left hh (by exact_mod_cast ha)
  have h0 : 0 < (exceptional a).im := by
    have he := pow_im (2*a) 1
    rw [pow_one,Nat.cast_one,one_mul] at he
    rw [exceptional,neg_im,conj_im,neg_neg,he]
    exact Real.sin_pos_of_pos_of_lt_pi hh hh'
  refine mem_filter.mpr ⟨(mem_puncture ho.pos).mpr ⟨fun h => ?_,?_⟩,h0⟩
  · simp [h] at h0
  rw [exceptional,ho.neg_pow,← map_pow,half_neg (edge_root (by omega)) ho.pos]
  simp

theorem special_order (ho : Odd a) (ha : 1 < a) : orderOf (exceptional a) = a := by
  have h := (step ho (special_mem ho ha)).generator
  rw [show -(exceptional a) = conj (edge (2*a)) by simp [exceptional]] at h
  have hp := (edge_root (by omega : 0 < 2*a)).map_of_injective (f := conj) (starRingEnd ℂ).injective
  have := h.eq_orderOf.trans hp.eq_orderOf.symm
  omega

theorem early_step (ha : 5 ≤ a) (hk : 2 ≤ k) (hk' : k ≤ a) :
    ∃ i : ℕ, 2*i < a ∧ a < 2*(k*i) ∧ k*i ≤ a := by
  by_cases h : a < 2*k
  · exact ⟨1,by omega,by simpa,by simpa⟩
  have hl := Nat.lt_mul_div_succ a (by omega : 0 < 2*k)
  have hu := Nat.mul_div_le a (2*k)
  have hd := Nat.div_le_div_left (by omega : 4 ≤ 2*k) (by omega : 0 < 4) (a := a)
  refine ⟨a/(2*k)+1,by omega,by rwa [← mul_assoc],?_⟩
  rw [mul_assoc] at hu
  rw [mul_add,mul_one]
  omega

theorem negative_power (ha : 5 ≤ a) (hg : IsPrimitiveRoot g (2*a))
    (hi : g.im < 0) (hne : g ≠ conj (edge (2*a))) :
    ∃ i : ℕ, 2*i < a ∧ (g^i).re < 0 := by
  have hp : 0 < 2*a := by omega
  have hz := angle_pos hp
  have ht := half_angle (by omega : 0 < a)
  have : NeZero (2*a) := ⟨hp.ne'⟩
  obtain ⟨k,hk,he⟩ := (edge_root hp).eq_pow_of_pow_eq_one (ξ := conj g)
    (by rw [← map_pow,hg.pow_eq_one,map_one])
  have hpos : 0 < Real.sin (k * angle (2*a)) := by
    rw [← pow_im,he,conj_im]
    exact neg_pos.mpr hi
  have hk' : 2 ≤ k := by
    by_contra! h
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
    · simp at hpos
    rw [pow_one] at he
    exact hne (by rw [he];simp)
  have hka : k ≤ a := by
    by_contra! hl
    have h1 := mul_le_mul_of_nonneg_right (by exact_mod_cast hl.le : (a : ℝ) ≤ k) hz.le
    have h2 := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hk.le : (k : ℝ) ≤ 2*a) hz.le
    have h3 := Real.sin_nonneg_of_nonneg_of_le_pi
      (x := 2*Real.pi - k*angle (2*a)) (by linarith) (by linarith)
    rw [Real.sin_two_pi_sub] at h3
    linarith
  obtain ⟨i,h1,h2,h3⟩ := early_step ha hk' hka
  refine ⟨i,h1,?_⟩
  have hlt := mul_lt_mul_of_pos_right (by exact_mod_cast h2 : (a : ℝ) < 2 * ((↑(k*i) : ℝ))) hz
  have hle := mul_le_mul_of_nonneg_right (by exact_mod_cast h3 : (↑(k*i) : ℝ) ≤ a) hz.le
  rw [← conj_re (g^i),map_pow,← he,← pow_mul,pow_re,← Real.cos_pi_div_two]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)

theorem special_vertex (ha : 3 ≤ a) :
    Vertex (insert 0 (arc (-(exceptional a)) a)) 0 := by
  rw [show -(exceptional a) = conj (edge (2*a)) by simp [exceptional]]
  have hp := (edge_root (by omega : 0 < 2*a)).map_of_injective (f := conj) (starRingEnd ℂ).injective
  have hu := arc_unit hp (by omega)
  refine Chord.vertex_axis (general_insert_zero hu (arc_free hp (by omega)))
    (mem_insert_self ..) I_ne_zero ?_
  intro y hy
  rcases mem_insert.mp hy with rfl|hy
  · exact le_rfl
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hy
  have ht := angle_pos (by omega : 0 < 2*a)
  have hl := mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le : (i : ℝ) ≤ a) ht.le
  rw [half_angle (by omega)] at hl
  have hv := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hl
  simp [← map_pow,pow_im,hv]

end EvenRim

end Directions
