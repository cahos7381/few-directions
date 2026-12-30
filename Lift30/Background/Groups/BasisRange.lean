module

public import Lift30.Background.Groups.BasisAdd

/-!
# Uniform ordinary integer models for each target in a quadratic interval
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Full

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M L₀ : ℕ}

structure FullModel (A : Finset ℕ) (n m a : ℕ) : Prop where
  start : range a⊆A
  span : A⊆range m
  size : A.card=n
  sums_eq : sums A=Icc 1 m

theorem odd_model (ha : 3≤a) (hn : 2*a≤n) (hd : n≤d)
    (hh : d+3≤(n+3-2*a)*a) : ∃ A, FullModel A n (2*d-3) a := by
  have he : (n+3-2*a)*a=3*a+(n-2*a)*a := by
    rw [show n+3-2*a=3+(n-2*a) by omega,add_mul]
  obtain ⟨A,h₁,-,h₃,h₄,h₅⟩ := core (b:=n-2*a) ha (by omega) hd (by omega)
  exact ⟨A,h₁,h₃.trans (range_mono (by omega)),h₄,h₅⟩

theorem even_model (ha : 3≤a) (hn : 2*a+1≤n) (hd : n≤d+1)
    (hh : d+3≤(n+2-2*a)*a) : ∃ A, FullModel A n (2*d) a := by
  have he : (n+2-2*a)*a=3*a+(n-1-2*a)*a := by
    rw [show n+2-2*a=3+(n-1-2*a) by omega,add_mul]
  obtain ⟨A,h₁,h₂,h₃,h₄,h₅⟩ := core (b:=n-1-2*a) (n:=n-1) (d:=d) ha
    (by omega) (by omega) (by omega)
  have hx : d+1∉A := fun h => by have := mem_range.mp (h₃ h);omega
  refine ⟨insert (d+1) A,h₁.trans (subset_insert ..),?_,?_,extend ha (by omega) h₃ h₂ h₅⟩
  · exact insert_subset (mem_range.mpr (by omega)) (h₃.trans (range_mono (by omega)))
  rw [card_insert_of_notMem hx,h₄]
  omega

theorem model (ha : 3≤a) (hn : 2*a+1≤n) (hl : 2*n≤m+3)
    (hu : m+5≤2*((n+2-2*a)*a)) : ∃ A, FullModel A n m a := by
  by_cases hm : m%2=0
  · have h := even_model (d:=m/2) ha hn (by omega) (by omega)
    rwa [show 2*(m/2)=m by omega] at h
  have he : (n+3-2*a)*a=(n+2-2*a)*a+a := by
    rw [show n+3-2*a=(n+2-2*a)+1 by omega,Nat.succ_mul]
  have h := odd_model (n:=n) (d:=(m+3)/2) ha (by omega) (by omega) (by omega)
  rwa [show 2*((m+3)/2)-3=m by omega] at h

end Turn.Full

end Directions
