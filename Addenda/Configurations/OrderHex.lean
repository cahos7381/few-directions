module

public import Addenda.Configurations.OrderSix

/-!
# Why no new directions occur in the rational case
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Conductor

open Directions.Torsion IntermediateField

variable {x y u v w z p q : ℂ} {n h d e k : ℕ}

theorem sixth_imag (hx : x^6 = 1) (hn : conj x ≠ x) : (x-conj x)^2 = -3 := by
  have hu := unit_conj (pow_unit (by decide) hx)
  have hne : x^2-1 ≠ 0 := by
    intro he
    apply hn
    apply mul_left_cancel₀ (unit_ne (pow_unit (by decide) hx))
    rw [hu,←sq,sub_eq_zero.mp he]
  have h : x^4+x^2+1 = 0 := by
    apply mul_left_cancel₀ hne
    linear_combination hx
  apply mul_left_cancel₀ (pow_ne_zero 2 (unit_ne (pow_unit (by decide) hx)))
  linear_combination h + (x*conj x+1-2*x^2)*hu

theorem sixth_triad (hr : conj p = p) (hs : conj q = q)
    (hq : q ≠ 0) (ho' : ‖q‖ ≠ 1) (hu : u^6 = 1) (hv : (p+q*u)^6 = 1) :
    conj u = u := by
  by_contra hne
  have he : conj (p+q*u) ≠ p+q*u := by
    rw [map_add,map_mul,hr,hs]
    exact fun e => hne (mul_left_cancel₀ hq (add_left_cancel e))
  have h₁ := sixth_imag hu hne
  have h₂ := sixth_imag hv he
  rw [map_add,map_mul,hr,hs] at h₂
  have hsq : q^2 = 1 := by
    linear_combination (q^2*h₁-h₂)/3
  exact ho' (pow_unit (by decide) hsq)

theorem Base.sixth_cut (b : Base 6 p q)
    (hx : ∃ m : ℕ, 0 < m ∧ x^m = 1) (hy : ∃ m : ℕ, 0 < m ∧ y^m = 1)
    (hm : fan p x = fan q y) : x^6 = 1 ∧ y^6 = 1 := by
  rcases b.cut hx hy hm with h|⟨_,hy',hu,ht⟩
  · exact h
  by_cases hn : y^6 = 1
  · rw [mul_pow,hn,mul_one] at hu
    exact ⟨hu,hn⟩
  have he : (p+q*(x*y))^6 = 1 := by
    rw [pow_mul,ht.cube,mul_pow,Even.neg_pow (by decide : Even 6),hu,one_mul] at hy'
    exact hy'
  exact (b.not_real (b.mem_branch.mpr ⟨hy',hn,ht.cube⟩)
    (sixth_triad b.realL b.realR b.right b.off' hu he)).elim

theorem rational_base {a b : ℚ} (hp : a ≠ 0) (hq : b ≠ 0)
    (ho : a^2 ≠ 1) (ho' : b^2 ≠ 1) (hd : a^2 ≠ b^2) : Base 6 (a : ℂ) (b : ℂ) := by
  have off {c : ℚ} (hc : c^2 ≠ 1) : ‖(c:ℂ)‖ ≠ 1 := by
    intro he
    have h := unit_conj he
    rw [map_ratCast,←sq] at h
    exact hc (by exact_mod_cast h)
  exact ⟨by decide,by decide,⟨1,one_pow _,IntermediateField.algebraMap_mem _ a,IntermediateField.algebraMap_mem _ b⟩,map_ratCast _ _,
    map_ratCast _ _,by exact_mod_cast hp,by exact_mod_cast hq,off ho,off ho',by exact_mod_cast hd⟩


theorem hex_shape (hz : IsPrimitiveRoot z 6) :
    z^2 = z-1 ∧ z^3 = -1 ∧ z^4 = -z ∧ z^5 = 1-z ∧ conj z ≠ z := by
  have h₃ : z^3 = -1 := by
    have h : (z^3)^2 = (1:ℂ)^2 := by rw [←pow_mul,one_pow];exact hz.pow_eq_one
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left
      (hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have h₂ : z^2 = z-1 := by
    have hn : z+1 ≠ 0 := by
      intro he
      apply hz.pow_ne_one_of_pos_of_lt (show 2 ≠ 0 by decide) (by decide)
      rw [add_eq_zero_iff_eq_neg.mp he]
      norm_num
    apply mul_left_cancel₀ hn
    linear_combination h₃
  have h₄ : z^4 = -z := by rw [show 4 = 3+1 by rfl,pow_succ,h₃,neg_one_mul]
  have h₅ : z^5 = 1-z := by rw [show 5 = 4+1 by rfl,pow_succ,h₄,neg_mul,←pow_two,h₂,neg_sub]
  refine ⟨h₂,h₃,h₄,h₅,fun h => ?_⟩
  exact hz.pow_ne_one_of_pos_of_lt (show 2 ≠ 0 by decide) (by decide)
    (even_pow (pow_unit (by decide) hz.pow_eq_one) h (dvd_refl 2))

theorem six_roots (hz : IsPrimitiveRoot z 6) :
    roots 6 = {1,z,z-1,-1,-z,1-z} := by
  obtain ⟨h₂,h₃,h₄,h₅,_⟩ := hex_shape hz
  ext x
  rw [mem_roots (by decide)]
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := hz.eq_pow_of_pow_eq_one h
    interval_cases i <;> simp [h₂,h₃,h₄,h₅]
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact one_pow _
  · exact hz.pow_eq_one
  · rw [←h₂,pow_right_comm,hz.pow_eq_one,one_pow]
  · norm_num
  · rw [←h₄,pow_right_comm,hz.pow_eq_one,one_pow]
  rw [←h₅,pow_right_comm,hz.pow_eq_one,one_pow]

def marks (p : ℂ) : Finset ℂ := {p,-p,1-p,1+p}

theorem on_axis (hp : conj p = p) (ho : ‖p‖ ≠ 1) (ht : Sign x) :
    fan p x = 1 := by
  have hr : conj x = x := by rcases ht with rfl|rfl <;> simp
  have hn : x ≠ p := by
    intro he
    apply ho
    rw [←he]
    rcases ht with rfl|rfl <;> simp
  rw [fan,code,map_sub,hr,hp,div_self (sub_ne_zero.mpr hn)]

theorem hex_image (hz : IsPrimitiveRoot z 6) (hp : conj p = p) (ho : ‖p‖ ≠ 1) :
    (roots 6).image (fan p) = insert 1 ((marks p).image (fun t => fan t z)) := by
  have h₁ : fan p (z-1) = fan (1+p) z := by rw [fan,fan,show z-1-p = z-(1+p) by ring]
  have h₂ : fan p (-z) = fan (-p) z := by
    rw [fan,fan,show -z-p = -(z- -p) by ring,code_neg]
  have h₃ : fan p (1-z) = fan (1-p) z := by
    rw [fan,fan,show 1-z-p = -(z-(1-p)) by ring,code_neg]
  ext x
  simp only [six_roots hz,marks,image_insert,image_singleton,mem_insert,mem_singleton,
    h₁,h₂,h₃,on_axis hp ho (Or.inl rfl : Sign 1),on_axis hp ho (Or.inr rfl : Sign (-1))]
  tauto

end Conductor

end Directions
