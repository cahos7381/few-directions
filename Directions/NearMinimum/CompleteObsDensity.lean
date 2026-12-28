module

public import Directions.NearMinimum.CompleteObsModel

/-!
# Attainment at every fixed rational density strictly between zero and one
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

def start (d k D : ℕ) :=
  let t := bins d k D
  max (7*d) (max (2*t+5) (2*k*t+2*d))

theorem many (hk : 0<k) (hd : k<d) (hD : 2≤D) (hh : start d k D ≤ h) :
    ∃ r, Even r ∧ r ≤ h ∧ 7 ≤ r ∧ k*(h+2*bins d k D) ≤ d*r ∧
      h+bins d k D*r ≤ D*(h+2*bins d k D) := by
  let t := bins d k D
  let n := h+2*t
  have h₀ : 0<d := by omega
  have h₁ : 0<2*d := by omega
  obtain ⟨h₂,_,h₃⟩ := (max_le_iff.trans (and_congr_right' max_le_iff)).mp hh
  let r := 2*(k*n/(2*d)+1)
  have hl : k*n ≤ d*r := by
    have hh' := (Nat.div_lt_iff_lt_mul h₁).mp (Nat.lt_succ_self (k*n/(2*d)))
    unfold r
    linarith only [hh']
  have hu : d*r ≤ k*n+2*d := by
    unfold r
    linarith only [Nat.div_mul_le_self (k*n) (2*d)]
  have hr : r ≤ h := by
    apply Nat.le_of_mul_le_mul_left _ h₀
    apply hu.trans
    change 2*k*t+2*d ≤ h at h₃
    unfold n
    linarith only [Nat.mul_le_mul_right h (show k+1 ≤ d from hd),h₃]
  have hr' : 7 ≤ r := by
    apply Nat.le_of_mul_le_mul_right _ h₀
    rw [mul_comm r]
    exact h₂.trans ((Nat.le_add_right h (2*t)).trans
      ((Nat.le_mul_of_pos_left n hk).trans hl))
  refine ⟨r,even_two_mul _,hr,hr',hl,?_⟩
  change h+t*r ≤ D*n
  have h₄ : t*k ≤ d*(D-1) := Nat.div_mul_le_self ..
  have h₅ : d*(D-1)+d=d*D := by
    calc
      _ = d*(D-1+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤D)]
  apply Nat.le_of_mul_le_mul_left _ h₀
  have h₆ : t*k+d ≤ d*D := by omega
  have h₇ : n=h+2*t := rfl
  linarith only [Nat.mul_le_mul_left t hu,Nat.mul_le_mul_right n h₆,congrArg (d*·) h₇]

theorem attain (hk : 0<k) (hd : k<d) (hD : 2≤D) (he : Even h)
    (hh : start d k D ≤ h) :
    ∃ P I T, Exact P (poly h) (h+2*bins d k D) (2*bins d k D)
      ((bins d k D+1)*h+(bins d k D)^2) ∧ Config P I T ∧
      k*P.card ≤ d*I.card ∧ (data P I T).card ≤ D*P.card ∧
      (data P I T).card=h+bins d k D*I.card := by
  obtain ⟨r,hr,hr',h₁,h₂,h₃⟩ := many hk hd hD hh
  obtain ⟨I,T,rows,hc⟩ := choose_rows (h₁.trans hr') he hr' hr h₁
  have ht := (max_le_iff.mp (max_le_iff.mp hh).2).1
  obtain ⟨P,hp,hg,hu⟩ := rows.model_exact (h₁.trans hr') he ht
  exact ⟨P,I,T,hp,hg,by rwa [hp.size,hc],by rwa [hp.size,hu,hc],hu⟩

end RimRows

end Directions
