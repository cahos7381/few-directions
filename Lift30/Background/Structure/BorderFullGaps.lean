module

public import Lift30.Background.Structure.BorderFullLabels

/-!
# The exact two-gap condition for full direction coverage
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
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


def goodGap (p q r : ℕ) : Prop :=
  (1≤r ∧ r+2≤q) ∨ (p≤r ∧ r+3≤p+q)

theorem Layout.residue (o : Layout g p q r N) (hj : j<N) :
    g^j∈products (block g p q r) ↔ occupied p q r j ∨ occupied p q r (j+N) := by
  rw [o.labels]
  have hv := o.space
  have hd := large_step o.prim le_rfl
  have hz := o.prim.ne_zero o.positive.ne'
  constructor
  · rintro ⟨i,hi,he⟩
    have hl : i<2*N := by unfold occupied at hi;omega
    by_cases hh : i<N
    · rw [hd.inj hz hh hj he] at hi
      exact .inl hi
    have he' : g^(i-N)=g^j := by
      rw [←he]
      calc
        _ = g^(i-N)*g^N := by rw [o.prim.pow_eq_one,mul_one]
        _ = _ := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
    have := hd.inj hz (by omega) hj he'
    exact .inr (by rwa [show j+N=i by omega])
  rintro (h|h)
  · exact ⟨_,h,rfl⟩
  exact ⟨_,h,by rw [pow_add,o.prim.pow_eq_one,mul_one]⟩

theorem Layout.cover (o : Layout g p q r N) (hn : N+2=2*(p+q)) :
    products (block g p q r)=roots N ↔ goodGap p q r := by
  have hp := o.long
  have hq := o.short
  have hl := o.lower
  have hh := o.upper
  have ht := o.space
  constructor
  · intro h
    have hm (j : ℕ) (hj : j<N) : occupied p q r j ∨ occupied p q r (j+N) :=
      (o.residue hj).mp (by rw [h];exact power_root o.positive o.prim.pow_eq_one _)
    have h₁ := hm 0 (by omega)
    have h₂ := hm (2*p-2) (by omega)
    unfold occupied at h₁ h₂
    unfold goodGap
    omega
  intro h
  apply Subset.antisymm (Rim.product_in o.positive o.root)
  intro x hx
  have : NeZero N := ⟨o.positive.ne'⟩
  obtain ⟨j,hj,rfl⟩ := o.prim.eq_pow_of_pow_eq_one ((mem_roots o.positive).mp hx)
  apply (o.residue hj).mpr
  unfold goodGap at h
  unfold occupied
  omega

end Turn.Margin

end Directions
