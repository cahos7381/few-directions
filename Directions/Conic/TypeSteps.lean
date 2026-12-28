module

public import Directions.Conic.JamisonShapes

/-!
# A progression of distinct indices in a short interval has step one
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


theorem step_bound (a : ℕ → ℕ) (hn : 3≤n)
    (ha : ∀ i<n, a i<n) (he : a 0≠a 1)
    (hs : ∀ i, i+2<n → a i+a (i+2)=2*a (i+1)) :
    a 1=a 0+1 ∨ a 0=a 1+1 := by
  have h (j : ℕ) (hj : j+1<n) : a (j+1)+a 0=a j+a 1 := by
    induction j with
    | zero => simp [add_comm]
    | succ j ih =>
      change a (j+2)+a 0=a (j+1)+a 1
      have := ih (by omega)
      have := hs j (by omega)
      omega
  by_contra! hv
  have hh (j : ℕ) (hj : j<n) : (a 0<a 1 → 2*j≤a j) ∧ (a 1<a 0 → a j+2*j≤a 0) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have := ih (by omega)
      have := h j hj
      constructor <;> intro <;> omega
  have := hh (n-1) (by omega)
  have := ha (n-1) (by omega)
  have := ha 0 (by omega)
  omega

theorem index_midpoint (hd : Distinct g (2*n-2)) (hg : g≠0)
    (hi : i<n) (hj : j<n) (hk : k<n) (he : i≠k)
    (hc : g^i*g^k=(g^j)^2) : i+k=2*j := by
  rw [←pow_add,←pow_mul] at hc
  by_cases hh : j*2<2*n-2
  · have := hd.inj hg (by omega) hh hc
    omega
  have hx : i+k-1=j*2-1 := by
    apply hd.inj hg (by omega) (by omega)
    apply mul_right_cancel₀ hg
    rw [←pow_succ,←pow_succ,Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega),hc]
  omega

end Turn.Shapes

end Directions
