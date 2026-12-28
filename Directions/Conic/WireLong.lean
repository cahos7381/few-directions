module

public import Directions.Conic.WireGuard

/-!
# A single projection for an entire run of partners
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

variable {Q : ℕ → ℂ}
def Secure (P : Finset ℂ) (s n : ℕ) (p : ℂ) :=
  whole P s (n+2) p ∧ ∀ i≤n, whole P (s+i) (n+18) (route P s p i)

structure WideLanes (n : ℕ) (P X : Finset ℂ) (i : ℕ) (rev : Bool) (Q : ℕ → ℂ) (z : ℤ) : Prop where
  pair : ∀ j≤n, Edge P i (Q j) (next P i (Q j))
  first : ∀ j≤n, Q j∈X
  second : ∀ j≤n, next P i (Q j)∈X
  rank : ∀ j≤n, lane P i rev (Q j) = z+2*j
  mate : ∀ j≤n, lane P i rev (next P i (Q j)) = z+2*j-1


namespace Regular
variable (hP : Regular P)
include hP

theorem both (h : Secure P s n p) (ht : Tied P s p X) (hi : i≤n) :
    Tied P (s+i) (route P s p i) X :=
  hP.other_path h.1 ht (by omega : i+1<n+2) (fun j hj => h.2 i hi j (by omega))

theorem long_last (h : Secure P s n p) (ht : Tied P s p X) (hj : j≤n) :
    let q := route P s p j
    Edge P (s+n+1) q (next P (s+n+1) q) ∧ q∈X ∧ next P (s+n+1) q∈X ∧
    step P (s+n+1) q = -step P s p ∧
    place P (s+n+1) q = place P s p + (2*(j:ℤ)-n+2)*step P s p := by
  let q := route P s p j
  have hq : whole P (s+j) (n+18) q := h.2 j hj
  have hy := hP.both h ht hj
  obtain ⟨hr,hv⟩ := hP.routing hq hy (by omega : n-j<(n+18))
  unfold route at hr hv
  rw [show s+j+(n-j)+1=s+n+1 by omega] at hr hv
  obtain ⟨hm,he⟩ := hP.routing h.1 ht (by omega : j<(n+2))
  have hs := hP.swap he
  obtain ⟨a₀,a₁⟩ := hP.forward h.1 (show j+1<(n+2) by omega)
  obtain ⟨c₀,c₁⟩ := hP.forward hq (by omega : 1<(n+18))
  obtain ⟨b₀,b₁⟩ := hP.forward hq (by omega : (n+1)-j<(n+18))
  rw [show s+j+((n+1)-j)=s+n+1 by omega] at b₀ b₁
  have ht' : step P (s+j) q = -step P s p := c₀.symm.trans (hs.2.1.trans (congrArg Neg.neg a₀))
  refine ⟨hv,hm,hr,b₀.trans ht',?_⟩
  rw [ht'] at b₁ c₁
  rw [Nat.cast_sub (by omega : j≤(n+1)),Nat.cast_succ] at b₁
  rw [Nat.cast_succ] at a₁
  rw [Nat.cast_one] at c₁
  change place P (s+n+1) q=_
  have hd : place P (s+j+1) q=place P (s+(j+1)) p+step P s p :=
    hs.2.2.1.trans (congrArg (place P (s+(j+1)) p + ·) a₀)
  linear_combination b₁ - c₁ + hd + a₁

end Regular

namespace Regular
variable (hP : Regular P)
include hP

theorem long_lanes (h : Secure P s n p) (ht : Tied P s p X) :
    ∃ rev z, WideLanes n P X (s+n+1) rev (route P s p) z := by
  have he (j) (hj : j≤n) := hP.long_last h ht hj
  have hr (j) (hj : j≤n) :
      place P (s+n+1) (next P (s+n+1) (route P s p j)) =
      place P s p + (2*(j:ℤ)-n+1)*step P s p := by
    have hy := he j hj
    rw [(hP.swap hy.1).2.2.1,hy.2.2.2.1,hy.2.2.2.2]
    ring
  rcases (hP.swap ((h.1 0 (by omega)).vertical (by decide : 0<6))).1 with hh|hh
  all_goals simp only [Nat.add_zero] at hh
  · refine ⟨false,place P s p-n+2,fun j hj => (he j hj).1,fun j hj => (he j hj).2.1,
      fun j hj => (he j hj).2.2.1,?_,?_⟩
    · intro j hj
      simp only [lane,Bool.false_eq_true,ite_false,(he j hj).2.2.2.2,hh]
      ring
    intro j hj
    simp only [lane,Bool.false_eq_true,ite_false,hr j hj,hh]
    ring
  refine ⟨true,-place P s p-n+2,fun j hj => (he j hj).1,fun j hj => (he j hj).2.1,
    fun j hj => (he j hj).2.2.1,?_,?_⟩
  · intro j hj
    simp only [lane,ite_true,(he j hj).2.2.2.2,hh]
    ring
  intro j hj
  simp only [lane,ite_true,hr j hj,hh]
  ring

end Regular

end Wiring

end Directions
