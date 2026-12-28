module

public import Directions.Occupancy.FourNecessary

/-!
# Arcs in a winding order

Among a consecutive powers of a primitive 2a-th root with a odd, the
chord products have exponents 1 through 2a−3. The signed diagonal adds
just the exponent 2a−1. The choice of generator will put the origin
strictly inside the convex hull.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Pointwise

namespace Phase

variable {g : ℂ} {a : ℕ}

theorem arc_unit_of_order {k : ℕ} (hg : IsPrimitiveRoot g k) (hk : 0 < k) :
    UnitSet (arc g a) := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_arc.mp hx
  rw [norm_pow,norm_eq_one_of_pow_eq_one hg.pow_eq_one (by omega),one_pow]

theorem arc_unit (hg : IsPrimitiveRoot g (2*a)) (ha : 0 < a) :
    UnitSet (arc g a) := arc_unit_of_order hg (by omega)

theorem arc_free (hg : IsPrimitiveRoot g (2*a)) (ha : 0 < a) :
    AntipodeFree (arc g a) := by
  intro x hx hn
  obtain ⟨j,hj,rfl⟩ := mem_arc.mp hx
  obtain ⟨i,hi,hi'⟩ := mem_arc.mp hn
  have he : g^i = g^(a+j) := by rw [hi',pow_add,half_neg hg ha,neg_one_mul]
  have := hg.pow_inj (by omega : i < 2*a) (by omega : a+j < 2*a) he
  omega

def strip (g : ℂ) (a : ℕ) := (range (2*a-3)).image (fun j => -(g^(j+1)))

theorem mem_strip {z : ℂ} :
    z ∈ strip g a ↔ ∃ i, 1 ≤ i ∧ i ≤ 2*a-3 ∧ -(g^i) = z := by
  simp only [strip,mem_image,mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j+1,by omega,by omega,rfl⟩
  rintro ⟨i,hi,hi',rfl⟩
  exact ⟨i-1,by omega,by rw [Nat.sub_add_cancel hi]⟩

theorem arc_codes_of_order {k : ℕ} (hg : IsPrimitiveRoot g k) (ha : 3 ≤ a)
    (hk : a ≤ k) : codes (arc g a) = strip g a := by
  have hu := arc_unit_of_order (a := a) hg (by omega)
  ext z
  rw [mem_strip]
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hz
    rw [code_chord (hu _ hx) (hu _ hy) hne]
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_arc.mp hy
    have : i ≠ j := fun e => hne (by rw [e])
    exact ⟨i+j,by omega,by omega,by rw [pow_add]⟩
  rintro ⟨i,hi,hi',rfl⟩
  let j := min i (a-1)
  have hj : j < a := by unfold j; omega
  have hk : i-j < j := by unfold j; omega
  have hx : g^j ∈ arc g a := mem_arc.mpr ⟨_,hj,rfl⟩
  have hy : g^(i-j) ∈ arc g a := mem_arc.mpr ⟨_,by omega,rfl⟩
  have hn : g^j ≠ g^(i-j) := fun e => hk.ne' (hg.pow_inj (by omega) (by omega) e)
  refine mem_codes.mpr ⟨_,hx,_,hy,hn,?_⟩
  rw [code_chord (hu _ hx) (hu _ hy) hn,← pow_add,
    Nat.add_sub_of_le (show j ≤ i from min_le_left ..)]

theorem arc_codes (hg : IsPrimitiveRoot g (2*a)) (ha : 3 ≤ a) :
    codes (arc g a) = strip g a := arc_codes_of_order hg ha (by omega)

theorem winding_codes (hg : IsPrimitiveRoot g (2*a)) (ha : 3 ≤ a) (ho : Odd a) :
    codes (insert 0 (arc g a)) = insert (-(g^(2*a-1))) (strip g a) := by
  rw [codes_centre (arc_unit hg (by omega)),arc_codes hg ha]
  have he (i : ℕ) : (g^i)^2 = -(g^(a+2*i)) := by
    rw [pow_add,half_neg hg (by omega),neg_one_mul,neg_neg,← pow_mul,mul_comm i]
  have hp (j : ℕ) : g^(2*a+j) = g^j := by rw [pow_add,hg.pow_eq_one,one_mul]
  rw [Nat.odd_iff] at ho
  apply Subset.antisymm
  · refine union_subset (subset_insert ..) ?_
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
    rw [he]
    by_cases h : a+2*i = 2*a-1
    · rw [h]
      exact mem_insert_self ..
    apply mem_insert_of_mem
    rw [mem_strip]
    by_cases h' : a+2*i < 2*a
    · exact ⟨a+2*i,by omega,by omega,rfl⟩
    exact ⟨2*i-a,by omega,by omega,by
      rw [show a+2*i = 2*a+(2*i-a) by omega,hp]⟩
  refine insert_subset (mem_union_right _ ?_) (subset_union_left ..)
  exact mem_image.mpr ⟨_,mem_arc.mpr ⟨a/2,by omega,rfl⟩,by rw [he,show a+2*(a/2)=2*a-1 by omega]⟩

theorem winding_count (hg : IsPrimitiveRoot g (2*a)) (ha : 3 ≤ a) (ho : Odd a) :
    (lines (insert 0 (arc g a))).card + 2 = 2*a := by
  have hn : -(g^(2*a-1)) ∉ strip g a := by
    rw [mem_strip]
    rintro ⟨i,hi,hi',he⟩
    have := hg.pow_inj (by omega : i < 2*a) (by omega : 2*a-1 < 2*a) (neg_inj.mp he)
    omega
  rw [card_lines,winding_codes hg ha ho,card_insert_of_notMem hn,strip,card_image_of_injOn,card_range]
  · omega
  intro i hi j hj he
  rw [mem_coe,mem_range] at hi hj
  exact Nat.succ.inj (hg.pow_inj (by omega) (by omega) (neg_inj.mp he))

theorem winding_generator (ha : 5 ≤ a) (ho : Odd a) :
    ∃ g : ℂ, IsPrimitiveRoot g (2*a) ∧ g.re < 0 := by
  let u := exp (2 * Real.pi * I / a)
  have hu : IsPrimitiveRoot u a := isPrimitiveRoot_exp _ (by omega)
  have hm : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  refine ⟨-1*u,?_,?_⟩
  · rw [IsPrimitiveRoot.iff_orderOf,(Commute.all ..).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [← hm.eq_orderOf,← hu.eq_orderOf]; exact Nat.coprime_two_left.mpr ho),
      ← hm.eq_orderOf,← hu.eq_orderOf]
  rw [neg_one_mul,neg_re,neg_lt_zero]
  have hx : 2 * (Real.pi : ℂ) * I / a = ((2*Real.pi / (a : ℝ) : ℝ) : ℂ) * I := by
    push_cast
    ring
  unfold u
  rw [hx,exp_ofReal_mul_I_re]
  apply Real.cos_pos_of_mem_Ioo
  have ha' : (5 : ℝ) ≤ a := by exact_mod_cast ha
  have hp := Real.pi_pos
  constructor
  · exact lt_trans (neg_lt_zero.mpr (by positivity)) (by positivity)
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < a)]
  nlinarith

end Phase

end Directions
