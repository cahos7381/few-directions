module

public import Lift30.Background.Groups.BeadIsometry

/-!
# Effect of rotations and inversion on the two missing labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Neck

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
theorem scale_border (e : Border S N) (hx : x∈roots N) : Border (shift x S) N := by
  have hn := unit_ne (roots_unit e.pos hx)
  exact ⟨e.large,shift_roots e.pos hx e.sub,by rw [shift_size hn,e.size],
    by rw [shift_lines hn,e.count]⟩

theorem inverse_border (e : Border S N) : Border S⁻¹ N := by
  refine ⟨e.large,inverse_sub e.pos e.sub,by rw [card_inv,e.size],?_⟩
  rw [←shift_one S⁻¹,shift_reflect e.unit one_ne_zero,card_lines,card_codes_affine,
    ←card_lines,e.count]

theorem scale_gap (e : Border S N) (hx : x∈roots N) (ha : a∈absent S N) :
    x^2*a∈absent (shift x S) N := by
  refine mem_sdiff.mpr ⟨mul_mem_roots e.pos (by rw [sq];exact mul_mem_roots e.pos hx hx)
    (mem_sdiff.mp ha).1,?_⟩
  intro h
  obtain ⟨u,hu,v,hv,hn,he⟩ := (mem_products (scale_border e hx).unit).mp h
  obtain ⟨u,hu',rfl⟩ := mem_shift.mp hu
  obtain ⟨v,hv',rfl⟩ := mem_shift.mp hv
  rw [mul_mul_mul_comm,←sq] at he
  have hq := mul_left_cancel₀ (pow_ne_zero 2 (unit_ne (roots_unit e.pos hx))) he
  exact hn (congrArg (x*·) (e.equal hu' hv' (hq.symm ▸ ha)))

theorem inverse_gap (e : Border S N) (ha : a∈absent S N) : a⁻¹∈absent S⁻¹ N := by
  refine mem_sdiff.mpr ⟨inv_mem_roots e.pos (mem_sdiff.mp ha).1,?_⟩
  intro h
  obtain ⟨u,hu,v,hv,hn,he⟩ := (mem_products (inverse_border e).unit).mp h
  obtain ⟨u,hu',rfl⟩ := mem_inv.mp hu
  obtain ⟨v,hv',rfl⟩ := mem_inv.mp hv
  rw [←mul_inv,inv_inj] at he
  exact hn (congrArg Inv.inv (e.equal hu' hv' (he.symm ▸ ha)))

theorem absent_pair (e : Border S N) (ha : a∈absent S N) (hb : b∈absent S N)
    (hne : a≠b) : absent S N={a,b} := by
  symm
  exact eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩)
    (by rw [e.two,card_pair hne])

theorem inverse_pair (f : Pair S r d δ) : Pair S⁻¹ r d δ⁻¹ := by
  apply (pair_iff f.width f.depth f.odd f.step.inv).mpr
  exact ⟨inverse_border f.border,absent_pair (inverse_border f.border)
    (by simpa using inverse_gap f.border f.first) (inverse_gap f.border f.last)
    (f.step.inv.ne_one f.depth).symm⟩

theorem scale_pair (f : Pair S r d δ) (hx : x∈roots (2*r*d)) :
    absent (shift x S) (2*r*d)={x^2,x^2*δ} := by
  have hn := pow_ne_zero 2 (unit_ne (roots_unit f.hp hx))
  exact absent_pair (scale_border f.border hx) (by simpa using scale_gap f.border hx f.first)
    (scale_gap f.border hx f.last) (fun h => f.ne (mul_left_cancel₀ hn (by rw [mul_one];exact h.symm)))

end Turn.Neck

end Directions
