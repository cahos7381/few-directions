module

public import Lift30.Background.Results.JamisonBorderAngle

/-!
# Recovering the two distinguished lifts of the squared interval
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


theorem swap_square (g : ℂ) (i : ℕ) : (g^i)^2=(g^2)^i := by
  rw [←pow_mul,mul_comm,pow_mul]

theorem staggered_mem (hq : 1≤q) :
    x∈staggered g q ↔ x=1 ∨ x= -(g^q) ∨ ∃ i, 1≤ i ∧ i<q ∧ (g^2)^i=x^2 := by
  rw [staggered,mem_twinSet]
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · by_cases h : i=0
      · exact .inl (by rw [h,pow_zero])
      exact .inr (.inr ⟨i,by omega,hi,(swap_square ..).symm⟩)
    rw [neg_mul,←pow_succ']
    by_cases h : i+1=q
    · exact .inr (.inl (by rw [h]))
    exact .inr (.inr ⟨i+1,by omega,by omega,by rw [neg_sq,swap_square]⟩)
  rintro (rfl|rfl|⟨i,hi,hl,he⟩)
  · exact .inl ⟨0,by omega,pow_zero _⟩
  · exact .inr ⟨q-1,by omega,by rw [neg_mul,←pow_succ',Nat.sub_add_cancel hq]⟩
  rw [←swap_square] at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact .inl ⟨_,hl,h⟩
  exact .inr ⟨i-1,by omega,by rw [neg_mul,←pow_succ',Nat.sub_add_cancel hi,h,neg_neg]⟩

theorem staggered_square (hq : 1≤q) :
    (staggered g q).image (·^2)=arc (g^2) (q+1) := by
  ext x
  rw [mem_image,mem_arc]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases (staggered_mem hq).mp hy with rfl|rfl|⟨i,hi,hl,he⟩
    · exact ⟨0,by omega,by simp⟩
    · exact ⟨q,by omega,by rw [neg_sq,swap_square]⟩
    exact ⟨i,by omega,he⟩
  rintro ⟨i,hi,rfl⟩
  by_cases h : i=q
  · exact ⟨_,(staggered_mem hq).mpr (.inr (.inl rfl)),by rw [h,neg_sq,swap_square]⟩
  exact ⟨_,mem_twinSet.mpr (.inl ⟨i,by omega,rfl⟩),swap_square ..⟩

theorem staggered_tips (hg : ‖g‖=1) (hq : 3≤q) (hd : Distinct (g^2) (2*q))
    (hx : x∈staggered g q) :
    (x^2=1 → x=1) ∧ (x^2=(g^2)^q → x= -(g^q)) := by
  have ht : (g^2)^q≠1 := hd _ (by omega) (by omega)
  rcases (staggered_mem (by omega : 1≤q)).mp hx with rfl|rfl|⟨i,hi,hl,he⟩
  · exact ⟨fun _ => rfl,fun h => (ht (by rw [←h,one_pow])).elim⟩
  · exact ⟨fun h => (ht (by rwa [neg_sq,swap_square] at h)).elim,fun _ => rfl⟩
  refine ⟨fun h => (hd _ hi (by omega) (he.trans h)).elim,fun h => ?_⟩
  have := hd.inj (pow_ne_zero 2 (unit_ne hg)) (by omega) (by omega) (he.trans h)
  omega

end Turn.Margin

end Directions
