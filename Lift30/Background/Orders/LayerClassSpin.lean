module

public import Lift30.Background.Results.JamisonCloseSharp

/-!
# Comparing the steps of short projected arcs, including two-point arcs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Wheel

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d α β : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Petals

open Turn.Neck


theorem on_two : x∈arc g 2 ↔ x=1 ∨ x=g := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp h
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> simp
  rintro (rfl|rfl)
  · exact mem_arc.mpr ⟨0,by decide,pow_zero _⟩
  exact mem_arc.mpr ⟨1,by decide,pow_one _⟩

theorem projected_step (hk : 2≤k) (hd : Distinct g (2*k)) (hg : g≠0)
    (hw : Distinct w (2*k)) (hz : z≠0) (hw' : w≠0)
    (hs : ∀ i<k, z*w^i∈arc g k) : w=g ∨ w=g⁻¹ := by
  by_cases hn : 3≤k
  · exact ratio_step hn (fun i hi hl => hd i hi (by omega)) hg (fun i hi hl => hw i hi (by omega)) hz hw' hs
  rw [show k=2 by omega] at hs
  have hf := hs 0 (by decide)
  have ht := hs 1 (by decide)
  rw [pow_zero,mul_one,on_two] at hf
  rw [pow_one,on_two] at ht
  have he : z*w≠z := fun h => hw 1 (by omega) (by omega) (by
    rw [pow_one];exact mul_left_cancel₀ hz (by rw [h,mul_one]))
  rcases hf with rfl|rfl
  · exact .inl (by simpa using ht.resolve_left he)
  exact .inr (eq_inv_of_mul_eq_one_right (ht.resolve_right he))

theorem arc_rigid (hk : 2≤k) (hd : Distinct g (2*k)) (hg : g≠0)
    (h : ∀ i<k, z*g^i∈arc g k) : z=1 := by
  obtain ⟨j,hj,he⟩ := mem_arc.mp (h 0 (by omega))
  rw [pow_zero,mul_one] at he
  by_cases ha : j=0
  · rw [←he,ha,pow_zero]
  obtain ⟨l,hl,hv⟩ := mem_arc.mp (h (k-j) (by omega))
  rw [←he,←pow_add,Nat.add_sub_of_le hj.le] at hv
  exact (hl.ne (hd.inj hg (by omega) (by omega) hv)).elim

end Turn.Wheel

end Directions
