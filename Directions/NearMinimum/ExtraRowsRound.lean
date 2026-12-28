module

public import Directions.NearMinimum.ExtraRowsEmbed

/-!
# Rounding an even number of rows once across the rotation classes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace ManyRim

open Views Views.Spread Observers LinearBound CompleteViews RimRows
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d h g l : ℕ}
    {V Z : Finset (ℂ × ℂ)} {e e' : ℂ × ℂ}

def beginAt (d l t : ℕ) := 8+4*t+2*(l+2)+2*d+d*l*(2*(l+2)+2*t)

theorem rounding (hd : 0<d) (hk : 0<k) (ht : 0<t) (hl : k < d*l)
    (hb : t*k+d*l ≤ d*D) (hn : beginAt d l t ≤ n) (hh : h+2*t=n+n%2) :
    ∃ r, Even r ∧ k*n ≤ d*r ∧ d*r < k*n+2*d ∧ r+l*(2*(l+2)) ≤ l*h ∧ l*h+t*r ≤ D*n := by
  have h₁ : 0<2*d := by omega
  have hp : 0<l := Nat.pos_of_mul_pos_left (hk.trans hl)
  have hs : 2*d+d*l*(2*(l+2)+2*t) ≤ n := by unfold beginAt at hn;omega
  let r := 2*((k*n-1)/(2*d)+1)
  have h₀ : k*n ≤ d*r := by
    have hh' := (Nat.div_lt_iff_lt_mul h₁).mp (Nat.lt_succ_self ((k*n-1)/(2*d)))
    unfold r
    linarith only [hh',show k*n ≤ k*n-1+1 by omega]
  have hu : d*r < k*n+2*d := by
    unfold r
    have he : 0<k*n := Nat.mul_pos hk (by omega)
    linarith only [Nat.div_mul_le_self (k*n-1) (2*d),show k*n-1+1=k*n by omega]
  refine ⟨r,even_two_mul _,h₀,hu,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [hu,hs,Nat.mul_le_mul_right n (show k+1 ≤ d*l from hl),
      Nat.mul_le_mul_left (d*l) (show n≤h+2*t by omega)]
  have he : l+2*t≤2*t*l+1 := by
    nlinarith only [ht,hp]
  apply Nat.le_of_lt_succ
  apply lt_of_mul_lt_mul_left' (a:=d)
  linarith only [Nat.mul_lt_mul_of_pos_left hu ht,Nat.mul_le_mul_right n hb,
    Nat.mul_le_mul_left (d*l) (show h+2*t≤n+1 by omega),Nat.mul_le_mul_left d he]

theorem depth_lt (hd : 0<d) (k : ℕ) : k < d*depth d k := by
  rw [depth,mul_comm]
  exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)

theorem budget (ht : 0<spaces d k D) :
    depth d k < D ∧ spaces d k D*k + d*depth d k ≤ d*D := by
  have h₁ : depth d k < D := by
    by_contra! h
    simp [spaces,Nat.sub_eq_zero_of_le h] at ht
  have h₂ : spaces d k D*k ≤ d*(D-depth d k) := Nat.div_mul_le_self ..
  refine ⟨h₁, (Nat.add_le_add_right h₂ _).trans ?_⟩
  rw [←Nat.mul_add,Nat.sub_add_cancel h₁.le]


theorem every (hd : 0<d) (hk : 0<k) (ht : 0<spaces d k D)
    (hn : beginAt d (depth d k) (spaces d k D) ≤ n) :
    ∃ P A I T m, Exact P A n (2*spaces d k D) m ∧ Config P I T ∧
      k*n ≤ d*I.card ∧ d*I.card < k*n+2*d ∧ (data P I T).card ≤ D*n := by
  let t := spaces d k D
  let l := depth d k
  let h := n+n%2-2*t
  have hh : 8+4*t+2*(l+2) ≤ n := by
    change beginAt d l t ≤ n at hn
    unfold beginAt at hn
    omega
  have he : Even h := even_iff_two_dvd.mpr (by unfold h;omega)
  have h₀ : h+2*t=n+n%2 := by unfold h;omega
  obtain ⟨r,hr,hl,hu,hw,hb⟩ := rounding hd hk ht (depth_lt hd k) (budget ht).2 hn h₀
  obtain ⟨P,A,I,T,m,ha,hc,hi,hc'⟩ := modeled (by omega : 7≤h) he
    (by omega : 2*t+6 ≤ h) (by omega : 2*(l+2) ≤ h) hw hr h₀
  exact ⟨P,A,I,T,m,ha,hc,hi ▸ hl,hi ▸ hu,hc'.trans hb⟩

end ManyRim

end Directions
