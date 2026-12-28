module

public import Directions.Conic.WireLevel

/-!
# Ranks of sixteen consecutive partners at the last crossing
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


def lane (P : Finset ℂ) (i : ℕ) (rev : Bool) (x : ℂ) :=
  if rev then -place P i x else place P i x
def beam (P : Finset ℂ) (i : ℕ) (rev : Bool) (x : ℂ) :=
  if rev then -level (tilt P i) x else level (tilt P i) x

theorem beam_proj (P : Finset ℂ) (i : ℕ) (rev : Bool) :
    ∃ a b : ℝ, beam P i rev = proj a b := by
  cases rev
  · refine ⟨-tilt P i,1,?_⟩
    ext z
    simp only [beam,level,proj,Bool.false_eq_true,ite_false]
    ring
  refine ⟨tilt P i,-1,?_⟩
  ext z
  simp only [beam,level,proj,ite_true]
  ring

variable {Q : ℕ → ℂ} {rev : Bool}

structure Lanes (P X : Finset ℂ) (i : ℕ) (rev : Bool) (Q : ℕ → ℂ) (z : ℤ) : Prop where
  pair : ∀ j≤15, Edge P i (Q j) (next P i (Q j))
  first : ∀ j≤15, Q j∈X
  second : ∀ j≤15, next P i (Q j)∈X
  rank : ∀ j≤15, lane P i rev (Q j) = z+2*j
  mate : ∀ j≤15, lane P i rev (next P i (Q j)) = z+2*j-1

namespace Regular
variable (hP : Regular P)
include hP

theorem forward (h : whole P s n p) (hi : i<n) :
    step P (s+i) p = step P s p ∧ place P (s+i) p=place P s p+i*step P s p := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨he,ha⟩ := ih (by omega)
    refine ⟨(hP.keeps ((h _ (show i<n by omega)).first 0 (by decide))
      ((h _ hi).first 0 (by decide))).trans he,?_⟩
    change place P (s+i+1) p-place P (s+i) p = step P s p at he
    rw [Nat.cast_succ]
    linear_combination he + ha

theorem at_last (h : Intact P s 17 p) (ht : Tied P s p X) (hj : j≤15) :
    let q := route P s p j
    Edge P (s+16) q (next P (s+16) q) ∧ q∈X ∧ next P (s+16) q∈X ∧
    step P (s+16) q = -step P s p ∧
    place P (s+16) q = place P s p + (2*(j:ℤ)-13)*step P s p := by
  let q := route P s p j
  have hq : whole P (s+j) 18 q := (h j (by omega)).2
  have hy := hP.other_path h.whole ht (by omega : j+1<17) hq
  obtain ⟨hr,hv⟩ := hP.routing hq hy (by omega : 15-j<18)
  unfold route at hr hv
  rw [show s+j+(15-j)+1=s+16 by omega] at hr hv
  obtain ⟨hm,he⟩ := hP.routing h.whole ht (by omega : j<17)
  have hs := hP.swap he
  obtain ⟨a₀,a₁⟩ := hP.forward h.whole (show j+1<17 by omega)
  obtain ⟨c₀,c₁⟩ := hP.forward hq (by omega : 1<18)
  obtain ⟨b₀,b₁⟩ := hP.forward hq (by omega : 16-j<18)
  rw [show s+j+(16-j)=s+16 by omega] at b₀ b₁
  have ht' : step P (s+j) q = -step P s p := c₀.symm.trans (hs.2.1.trans (congrArg Neg.neg a₀))
  refine ⟨hv,hm,hr,b₀.trans ht',?_⟩
  rw [ht'] at b₁ c₁
  rw [Nat.cast_sub (by omega : j≤16),Nat.cast_ofNat] at b₁
  rw [Nat.cast_succ] at a₁
  rw [Nat.cast_one] at c₁
  change place P (s+16) q=_
  have hd : place P (s+j+1) q=place P (s+(j+1)) p+step P s p :=
    hs.2.2.1.trans (congrArg (place P (s+(j+1)) p + ·) a₀)
  linear_combination b₁ - c₁ + hd + a₁

end Regular

namespace Regular
variable (hP : Regular P)
include hP

theorem lanes (h : Intact P s 17 p) (ht : Tied P s p X) :
    ∃ rev z, Lanes P X (s+16) rev (route P s p) z := by
  have he (j) (hj : j≤15) := hP.at_last h ht hj
  have hr (j) (hj : j≤15) :
      place P (s+16) (next P (s+16) (route P s p j)) =
      place P s p + (2*(j:ℤ)-14)*step P s p := by
    have hy := he j hj
    rw [(hP.swap hy.1).2.2.1,hy.2.2.2.1,hy.2.2.2.2]
    ring
  rcases (hP.swap ((h 0 (by decide)).1.vertical (by decide : 0<6))).1 with hh|hh
  all_goals simp only [Nat.add_zero] at hh
  · refine ⟨false,place P s p-13,fun j hj => (he j hj).1,fun j hj => (he j hj).2.1,
      fun j hj => (he j hj).2.2.1,?_,?_⟩
    · intro j hj
      simp only [lane,Bool.false_eq_true,ite_false,(he j hj).2.2.2.2,hh]
      ring
    intro j hj
    simp only [lane,Bool.false_eq_true,ite_false,hr j hj,hh]
    ring
  refine ⟨true,-place P s p-13,fun j hj => (he j hj).1,fun j hj => (he j hj).2.1,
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
