module

public import Lift30.Background.Structure.BorderTypeMirror

/-!
# Lifting midpoint relations through a nearly full period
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


theorem hole_midpoint (hn : 7≤n) (hd : Distinct g (2*n-1)) (hg : g≠0)
    (hi : i≤n) (hj : j≤n) (hk : k≤n) (hi' : i≠1) (hj' : j≠1) (hk' : k≠1)
    (he : i≠k) (hc : g^i*g^k=(g^j)^2) :
    i+k=2*j ∨ (j=0 ∧ n-1≤ i ∧ n-1≤k) := by
  rw [←pow_add,←pow_mul] at hc
  by_cases h : j=0
  · rw [h,zero_mul,pow_zero] at hc
    have hl : 2*n-1≤ i+k := le_of_not_gt (fun h' => hd _ (by omega) h' hc)
    exact .inr ⟨h,by omega,by omega⟩
  have hx : i+k-2=j*2-2 := by
    apply hd.inj hg (by omega) (by omega)
    apply mul_right_cancel₀ (pow_ne_zero 2 hg)
    rw [←pow_add,←pow_add,Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega),hc]
  exact .inl (by omega)

theorem hole_midpoints (v : ℕ → ℕ) (hn : 7≤n) (ha : ∀ i, i+1<n → v i≤n)
    (h : ∀ i, i+3<n → v i+v (i+2)=2*v (i+1) ∨
      (v (i+1)=0 ∧ n-1≤v i ∧ n-1≤v (i+2))) (hi : i+3<n) :
    v i+v (i+2)=2*v (i+1) := by
  rcases h i hi with he|⟨he,hl,hr⟩
  · exact he
  by_cases hh : i+4<n
  · have hs := h (i+1) (by omega)
    rw [show i+1+2=i+3 by omega,show i+1+1=i+2 by omega] at hs
    have := ha (i+3) (by omega)
    omega
  have hs := h (i-1) (by omega)
  rw [show i-1+2=i+1 by omega,show i-1+1=i by omega] at hs
  have := ha (i-1) (by omega)
  omega

theorem tail_slope (v : ℕ → ℕ) (hs : ∀ i, i+3<n → v i+v (i+2)=2*v (i+1))
    (j : ℕ) (hj : j+2<n) : v (j+1)+v 0=v j+v 1 := by
  induction j with
  | zero => simp [add_comm]
  | succ j ih =>
    change v (j+2)+v 0=v (j+1)+v 1
    have := ih (by omega)
    have := hs j (by omega)
    omega

theorem tail_bound (v : ℕ → ℕ) (hn : 7≤n)
    (ha : ∀ i, i+1<n → v i≤n) (he : v 0≠v 1)
    (hs : ∀ i, i+3<n → v i+v (i+2)=2*v (i+1)) :
    v 1=v 0+1 ∨ v 0=v 1+1 := by
  have h := tail_slope v hs
  by_contra! hv
  have hh (j : ℕ) (hj : j+1<n) : (v 0<v 1 → 2*j≤v j) ∧ (v 1<v 0 → v j+2*j≤v 0) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have := ih (by omega)
      have := h j (by omega)
      constructor <;> intro <;> omega
  have := hh (n-2) (by omega)
  have := ha (n-2) (by omega)
  have := ha 0 (by omega)
  omega

theorem tail_locations (v : ℕ → ℕ) (hn : 7≤n)
    (ha : ∀ i, i+1<n → v i≤n) (hb : ∀ i, i+1<n → v i≠1)
    (he : v 0≠v 1) (hs : ∀ i, i+3<n → v i+v (i+2)=2*v (i+1)) :
    (v 0=2 ∧ v 1=3) ∨ (v 0=n ∧ v 1=n-1) := by
  have h := tail_slope v hs
  have hh (j : ℕ) (hj : j+1<n) :
      (v 1=v 0+1 → v j=v 0+j) ∧ (v 0=v 1+1 → v j+j=v 0) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have := ih (by omega)
      have := h j (by omega)
      constructor <;> intro <;> omega
  have := hh (n-2) (by omega)
  have := hh (n-3) (by omega)
  have := ha (n-2) (by omega)
  have := ha 0 (by omega)
  have := hb 0 (by omega)
  have := hb 1 (by omega)
  have := hb (n-2) (by omega)
  have := hb (n-3) (by omega)
  have := tail_bound v hn ha he hs
  omega

end Turn.Margin

end Directions
