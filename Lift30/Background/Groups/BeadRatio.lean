module

public import Lift30.Background.Groups.BeadMotions

/-!
# The unordered missing quotient up to inversion is an affine invariant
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
theorem split_pair (ha : a≠b) (he : ({a,b} : Finset ℂ)={x,y}) :
    a=x ∧ b=y ∨ a=y ∧ b=x := by
  have hv : a=x ∨ a=y := by
    rw [←mem_singleton (a:=y),←mem_insert,←he]
    exact mem_insert_self ..
  have hw : b=x ∨ b=y := by
    rw [←mem_singleton (a:=y),←mem_insert,←he]
    simp
  grind

theorem rotate_values (f : Pair S r d δ) (h : shift x S∈family (2*r*d) β) :
    x^2=1 ∧ β=δ ∨ x^2=δ⁻¹ ∧ β=δ⁻¹ := by
  obtain ⟨e,he⟩ := mem_family.mp h
  have hx := shift_param f.hp f.sub e.sub ⟨1,f.one⟩
  have hn := pow_ne_zero 2 (unit_ne (roots_unit f.hp hx))
  have hv : x^2≠x^2*δ := fun h => f.ne (mul_left_cancel₀ hn (by rw [mul_one];exact h.symm))
  rcases split_pair hv ((scale_pair f hx).symm.trans he) with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact .inl ⟨ha,by rw [←hb,ha,one_mul]⟩
  have ht := (inv_eq_of_mul_eq_one_left hb).symm
  exact .inr ⟨ht,ha.symm.trans ht⟩

theorem ratio_ne (hd : 1<d) (ho : Odd d) (hg : IsPrimitiveRoot δ d) : δ≠δ⁻¹ := by
  intro he
  have hw : δ^2=1 := by
    rw [sq]
    exact (congrArg (δ*·) he).trans (mul_inv_cancel₀ (hg.ne_zero (by omega)))
  have := Nat.le_of_dvd (by decide : 0<2) (hg.dvd_of_pow_eq_one 2 hw)
  rw [Nat.odd_iff] at ho
  omega

theorem ratio_invariant (f : Pair S r d δ) (h : T∈family (2*r*d) β)
    (hc : 5≤S.card) (he : affineClass S=affineClass T) : β=δ ∨ β=δ⁻¹ := by
  obtain ⟨x,-,ha|ha⟩ := (affine_iff f.border.unit (mem_family.mp h).1.unit hc).mp he
  · subst T
    exact (rotate_values f h).imp (·.2) (·.2)
  subst T
  simpa only [inv_inv,or_comm] using (rotate_values (inverse_pair f) h).imp
    (fun t => t.2) (fun t => t.2)

theorem same_ratio (f : Pair S r d δ) (h : Pair T r d δ)
    (hc : 5≤S.card) (he : affineClass S=affineClass T) :
    (∃ x : ℂ, x^2=1 ∧ shift x S=T) ∨ (∃ x : ℂ, x^2=δ ∧ shift x S⁻¹=T) := by
  have hh := mem_family.mpr ((pair_iff h.width h.depth h.odd h.step).mp h)
  have hn := ratio_ne f.depth f.odd f.step
  obtain ⟨x,-,ha|ha⟩ := (affine_iff f.border.unit h.border.unit hc).mp he
  · subst T
    exact .inl ⟨_,((rotate_values f hh).resolve_right fun h => hn h.2).1,rfl⟩
  subst T
  have hv := ((rotate_values (inverse_pair f) hh).resolve_left fun h => hn h.2).1
  rw [inv_inv] at hv
  exact .inr ⟨_,hv,rfl⟩

end Turn.Neck

end Directions
