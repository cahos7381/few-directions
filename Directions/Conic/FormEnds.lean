module

public import Directions.Conic.FormEven

/-!
# At most the two endpoints of a single run can be antipodal
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem apart_indices (hd : Distinct g (2*n-2)) (hg : g≠0)
    (hi : i<n) (hj : j<n) (he : g^i=-g^j) : i=0 ∨ j=0 := by
  have hh : Distinct (g^2) (n-1) := by
    intro k hk ht
    rw [←pow_mul]
    exact hd _ (by omega) (by omega)
  by_contra! h
  apply hh.sign hg (i:=i-1) (j:=j-1) (by omega) (by omega)
  apply mul_right_cancel₀ hg
  rw [mul_assoc,←pow_succ,←pow_succ,Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega),
    he,neg_one_mul]

theorem single_sign (hd : Distinct g (2*n-2)) (hg : g≠0)
    (hx : x∈arc g n) (hy : -x∈arc g n) : x=1 ∨ x=-1 := by
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
  obtain ⟨j,hj,he⟩ := mem_arc.mp hy
  rcases apart_indices hd hg hj hi he with h|h
  · right
    rw [h,pow_zero] at he
    rw [he,neg_neg]
  exact .inl (by rw [h,pow_zero])

theorem map_sign (hF : F 0=0) (x : ℂ) : F (-x)=-F x := by
  rw [affine_linear,affine_linear F x,hF,map_neg,add_zero,add_zero]

theorem no_mix (hF : F 0=0) (ha : F 1=1 ∨ F 1=-1) (hb : F g=1 ∨ F g=-1) :
    g=1 ∨ g=-1 := by
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact .inl (F.injective (hb.trans ha.symm))
  · exact .inr (F.injective (by rw [map_sign hF,ha,hb]))
  · exact .inr (F.injective (by rw [map_sign hF,ha,hb,neg_neg]))
  exact .inl (F.injective (hb.trans ha.symm))

end Turn.Shapes

end Directions
