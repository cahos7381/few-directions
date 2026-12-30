/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuExamples
public import Lift30.Torsion.FuRealize

/-!
# The four phases up to sign and polar duality
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

/-- Changing the sign rotates the endpoint set. Taking the reciprocal
of a real pole permutes the endpoints by a reflection. -/
def Companion (p q : ℂ) : Prop := p^2 = q^2 ∨ p^2*q^2 = 1

theorem primary_golden (hw : IsPrimitiveRoot w 60) : Golden (primary w) := by
  unfold Golden
  linear_combination ((primary w)^2 - primary w - 1)*primary_identity hw

theorem Golden.companion (hp : Golden p) (hq : Golden q) : Companion p q := by
  have he : (p^2 - q^2)*(p^2*q^2-1) = 0 := by
    unfold Golden at hp hq
    linear_combination q^2*hp - p^2*hq
  exact (mul_eq_zero.mp he).imp sub_eq_zero.mp sub_eq_zero.mp

theorem phase_eight (hw : IsPrimitiveRoot w 60) : IsPrimitiveRoot (w^8) 15 := by
  have hx : IsPrimitiveRoot (w^4) 15 := hw.pow (by decide) (by decide)
  have ht := hx.pow_of_coprime 2 (by decide)
  rw [← pow_mul] at ht
  exact ht

theorem phase_cases : ∀ n : Fin 15, n.val.Coprime 15 →
    ∃ i : Fin 5, i ≠ 0 ∧ (n.val = phase i ∨ n.val + phase i = 15) := by decide

theorem phase_index (hw : IsPrimitiveRoot w 60) (hu : IsPrimitiveRoot u 15) :
    ∃ i : Fin 5, i ≠ 0 ∧ (u = (w^phase i)^8 ∨ u * (w^phase i)^8 = 1) := by
  have hx := phase_eight hw
  obtain ⟨n,hn,rfl⟩ := hx.eq_pow_of_pow_eq_one hu.pow_eq_one
  have hc := (hx.pow_iff_coprime (by decide) n).mp hu
  obtain ⟨i,hi,hl⟩ := phase_cases ⟨n,hn⟩ hc
  change n = phase i ∨ n + phase i = 15 at hl
  refine ⟨i,hi,?_⟩
  rw [← pow_mul w (phase i) 8,mul_comm (phase i) 8,pow_mul]
  rcases hl with rfl|hl
  · exact Or.inl rfl
  exact Or.inr (by rw [← pow_add,hl,hx.pow_eq_one])

theorem phase_match (hw : IsPrimitiveRoot w 60) (hu : IsPrimitiveRoot u 15) :
    ∃ i : Fin 5, i ≠ 0 ∧ (radius w i)^2 = 2-u-u⁻¹ := by
  obtain ⟨i,hi,he⟩ := phase_index hw hu
  refine ⟨i,hi,?_⟩
  rw [radius,ite_eq_right hi,shifted_square (hw.pow_of_coprime _ (phase_coprime i))]
  rcases he with rfl|he
  · rfl
  have ht : (w^phase i)^8 = u⁻¹ := by
    apply mul_left_cancel₀ (hu.ne_zero (by decide))
    rw [he,mul_inv_cancel₀ (hu.ne_zero (by decide))]
  rw [ht,inv_inv]
  ring

theorem Secondary.companion (h : Secondary p) (hw : IsPrimitiveRoot w 60) :
    ∃ i : Fin 5, i ≠ 0 ∧ Companion p (radius w i) := by
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨i,hi,hr⟩ := phase_match hw hz
  exact ⟨i,hi,by rwa [Companion,hr]⟩

theorem radius_companion (hw : IsPrimitiveRoot w 60) (h : Golden p ∨ Secondary p) :
    ∃ i : Fin 5, Companion p (radius w i) := by
  rcases h with hg|hs
  · exact ⟨0,hg.companion (primary_golden hw)⟩
  obtain ⟨i,_,hi⟩ := hs.companion hw
  exact ⟨i,hi⟩

theorem Companion.polar (h : Companion p q) : ∃ s : ℂ, Sign s ∧ (p = s*q ∨ p*q = s) := by
  rcases h with he|he
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · exact ⟨1,Or.inl rfl,Or.inl (by rwa [one_mul])⟩
    exact ⟨-1,Or.inr rfl,Or.inl (by rwa [neg_one_mul])⟩
  rw [← mul_pow] at he
  exact ⟨p*q,sq_eq_one_iff.mp he,Or.inr rfl⟩

theorem dual_through (hp : conj p = p) (hq : conj q = q) (hs : p*q = u)
    {x y : ℂ} (hy : y ≠ 0) (he : Through q x y) (hu : Sign u) :
    Through p (u*x) (u*y⁻¹) := by
  have hu' : u^2 = 1 := sq_eq_one_iff.mpr hu
  rw [Through,hq] at he
  rw [Through,hp]
  apply mul_right_cancel₀ hy
  rw [show u*x*(u*y⁻¹) = x*y⁻¹ by rw [mul_mul_mul_comm,←sq,hu',one_mul]]
  rw [add_mul,add_mul,mul_assoc u y⁻¹,inv_mul_cancel₀ hy,mul_one]
  rw [show x*y⁻¹*p*y = x*p by field_simp]
  linear_combination -p*he + (1+x*y)*hs

end Directions.BandGap.Lift.Fu
