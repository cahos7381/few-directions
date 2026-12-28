module

public import Directions.NearMinimum.CompleteObsOdd

/-!
# Realizing the sharp exceptional count for every sufficiently large order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace RimRows

open Views.Spread LinearBound CompleteViews
open scoped Classical

variable {P A B X Y S : Finset ℂ} {a b : Tri} {x y z p q u v w : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r h D H L N Q C k t s d g : ℕ}

def first (d k D : ℕ) := max (start d k D+2*bins d k D)
  (max (7*d) (8*d+2*d*bins d k D+10))

theorem odd_rows (hk : 0<k) (hd : k<d) (hD : 2≤D)
    (hn : first d k D ≤ n) (hh : h-1+2*bins d k D=n) (hp : 7≤h) :
    ∃ r, Even r ∧ r+6 ≤ h ∧ 7 ≤ r ∧ k*n ≤ d*r ∧ h+bins d k D*r ≤ D*n := by
  let t := bins d k D
  have hd' : 0<d := by omega
  have h₁ : 0<2*d := by omega
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp (max_le_iff.mp hn).2
  change 8*d+2*d*t+10 ≤ n at h₃
  change h-1+2*t=n at hh
  have he : h+2*t=n+1 := by omega
  let r := 2*((k*n-1)/(2*d)+1)
  have hl : k*n ≤ d*r := by
    have hh' := (Nat.div_lt_iff_lt_mul h₁).mp (Nat.lt_succ_self ((k*n-1)/(2*d)))
    unfold r
    linarith only [hh',show k*n ≤ k*n-1+1 by omega]
  have hu : d*r < k*n+2*d := by
    unfold r
    have he' : 0<k*n := Nat.mul_pos hk (by omega)
    linarith only [Nat.div_mul_le_self (k*n-1) (2*d),show k*n-1+1=k*n by omega]
  have hr : r+6 ≤ h := by
    apply Nat.le_of_mul_le_mul_left _ hd'
    linarith only [hu,Nat.mul_le_mul_right n (show k+1 ≤ d from hd),
      congrArg (d*·) he,h₃,hd']
  have hr' : 7 ≤ r := by
    apply Nat.le_of_mul_le_mul_right _ hd'
    rw [mul_comm r]
    exact h₂.trans ((Nat.le_mul_of_pos_left n hk).trans hl)
  refine ⟨r,even_two_mul _,hr,hr',hl,?_⟩
  change h+t*r ≤ D*n
  have h₄ : t*k ≤ d*(D-1) := Nat.div_mul_le_self ..
  have h₅ : d*(D-1)+d=d*D := by
    calc
      _ = d*(D-1+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤D)]
  have h₆ : t*k+d ≤ d*D := by omega
  have ht : 0<t := Nat.div_pos (hd.le.trans
    (Nat.le_mul_of_pos_right _ (by omega : 0<D-1))) hk
  apply Nat.le_of_lt_succ
  apply lt_of_mul_lt_mul_left' (a:=d)
  linarith only [Nat.mul_lt_mul_of_pos_left hu ht,Nat.mul_le_mul_right n h₆,
    congrArg (d*·) he]

theorem every (hk : 0<k) (hd : k<d) (hD : 2≤D) (hn : first d k D ≤ n) :
    ∃ P A I T m, Exact P A n (2*bins d k D) m ∧ Config P I T ∧
      k*P.card ≤ d*I.card ∧ (data P I T).card ≤ D*P.card ∧
      (data P I T).card=n+n%2-2*bins d k D+bins d k D*I.card := by
  let t := bins d k D
  have hh := (max_le_iff.mp hn).1
  have h₀ : 7*d ≤ start d k D := le_max_left ..
  have h₁ : 2*t+5 ≤ start d k D := (le_max_left ..).trans (le_max_right ..)
  have ht : 7 ≤ 7*d := Nat.le_mul_of_pos_right _ (by omega)
  change start d k D+2*t ≤ n at hh
  let h := n+n%2-2*t
  have he : Even h := (even_iff_two_dvd.mpr (by unfold h;omega))
  by_cases hev : n%2=0
  · have heq : h+2*bins d k D=n := by change h+2*t=n;unfold h;omega
    obtain ⟨P,I,T,ha,hg,hr,hc,hb⟩ := attain hk hd hD he (by unfold h;omega)
    rw [heq] at ha
    exact ⟨P,poly h,I,T,_,ha,hg,hr,hc,hb⟩
  have h₂ : 7≤h := by unfold h;omega
  have heq : h-1+2*bins d k D=n := by change h-1+2*t=n;unfold h;omega
  obtain ⟨r,hr,hc,h₃,h₄,h₅⟩ := odd_rows hk hd hD hn heq h₂
  obtain ⟨P,A,I,T,ha,hg,hi,hu⟩ := odd_exact (k:=t) h₂ he (by unfold h;omega) hc hr h₃
  change Exact P A (h-1+2*bins d k D) _ _ at ha
  rw [heq] at ha
  exact ⟨P,A,I,T,_,ha,hg,by rwa [ha.size,hi],by rw [ha.size,hu];exact h₅,
    by rw [hi];exact hu⟩

end RimRows

end Directions
