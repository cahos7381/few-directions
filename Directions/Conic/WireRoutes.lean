module

public import Directions.Conic.WireArms

/-!
# Consecutive partners form a path on the conic with a fixed parallel shift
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


def route (P : Finset ℂ) (s : ℕ) (p : ℂ) (i : ℕ) := next P (s+i+1) p
def Safe (P : Finset ℂ) (s : ℕ) (p : ℂ) :=
  Good P s p ∧ whole P s 18 (next P (s+1) p)
def Intact (P : Finset ℂ) (s n : ℕ) (p : ℂ) := ∀ i<n, Safe P (s+i) p

theorem Intact.window (h : Intact P s n p) (hi : i+m≤n) : Intact P (s+i) m p :=
  fun j hj => by rw [add_assoc];exact h _ (by omega)

theorem Intact.whole (h : Intact P s n p) : Wiring.whole P s n p := fun i hi => (h i hi).1

theorem route_add (P : Finset ℂ) (s : ℕ) (p : ℂ) (i : ℕ) :
    win (route P s p) i=route P (s+i) p := by ext j; simp only [win,route,Nat.add_assoc]

namespace Regular
variable (hP : Regular P)
include hP

theorem row_step (h : Good P s p) (h' : Good P (s+1) p) :
    along P (s+1) p 1=along P s p 1 := by
  apply hP.place_inj (s+1) (h'.rows 1 (by decide)).mem (h.rows 1 (by decide)).mem
  have hb := hP.row_formula h (j:=1) (by decide)
  have hc := hP.row_formula h' (j:=1) (by decide)
  rw [hc.2,hP.track h.first (i:=1) (by decide),
    hP.sign h.first (i:=1) (by decide),hP.track (h.rows 1 (by decide)) (i:=1) (by decide),
    hb.1,hb.2]
  ring

theorem row_const (h : whole P s n p) (hi : i<n) :
    along P (s+i) p 1=along P s p 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (hP.row_step (h i (by omega)) (h _ hi)).trans (ih (by omega))

theorem routing (h : whole P s n p) (ht : Tied P s p X) (hi : i<n) :
    route P s p i∈X ∧ Edge P (s+i+1) p (route P s p i) :=
  ⟨(hP.interval h hi ht).holds 0 (by decide),(h _ hi).vertical (by decide : 1<6)⟩

theorem distinct (h : whole P s n p) (ht : Tied P s p X) (hm : m<n) :
    Distinct X (route P s p) m := by
  refine ⟨fun i hi => (hP.routing h ht (hi.trans_lt hm)).1,?_⟩
  intro i hi j hj he
  have hf := (hP.routing h ht (hi.trans_lt hm)).2
  rw [he] at hf
  exact Nat.add_left_cancel (Nat.add_right_cancel
    (hf.index (hP.routing h ht (hj.trans_lt hm)).2))

theorem sliding (h : whole P s n p) (ht : Tied P s p X) (hm : m<n) :
    Slide X (route P s p) m p (along P s p 1) := by
  have hl := (hP.arms (h 0 (by omega)) ht).1
  refine ⟨hP.distinct h ht hm,ht.root,hl,?_⟩
  intro i hi
  have hp := (hP.routing h ht (show i+1<n by omega)).2
  have hb := hP.array (h i (by omega)) (i:=1) (j:=1) (by decide) (by decide)
  rw [hP.row_const h (i:=i) (by omega)] at hb
  change Edge P (s+(i+1)+1) (along P s p 1) (route P s p i) at hb
  exact ⟨hp.ne.symm,hb.ne.symm,
    by rw [←hP.fan_edge hp,←hP.fan_edge hb,hp.same hb]⟩

theorem other_path (h : whole P s n p) (ht : Tied P s p X) (hi : i+1<n)
    (hc : whole P (s+i) 18 (route P s p i)) :
    Tied P (s+i) (route P s p i) X := by
  obtain ⟨Y,hy⟩ := hP.local_conic (hc 0 (by decide))
  have hy' := hP.interval hc (by decide : 1<18) hy
  have hp : p∈Y := by
    have hf := hy.holds 0 (by decide)
    change next P (s+i+1) (next P (s+i+1) p)∈Y at hf
    rwa [hP.reverse] at hf
  have he := hP.cross (h (i+1) hi) (hc 1 (by decide)) (hP.interval h hi ht) hy' hp
  exact he.symm ▸ hy

end Regular

end Wiring

end Directions
