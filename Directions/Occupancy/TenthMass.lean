module

public import Directions.Occupancy.TenthCopies

/-!
# Weight and overlap bounds for the sweep
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n h k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}

variable {D : Finset ℝ} {P S O X : Finset ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}

namespace Scene

variable {a : Scene S P D} {b : Table I R n q}

namespace Pull

open Table
variable (p : Pull a b E O Q A H)

def width (a : Scene S P D) (b : Table I R n q) (Q : ℕ × ℂ → Coeff) (e : ℕ × ℂ) :=
  copies a I Q e + charge (b.mult e)

def light (a : Scene S P D) (I : Finset ℕ) (Q : ℕ × ℂ → Coeff)
    (E : Finset (ℕ × ℂ)) (H : ℕ) := E.filter fun e => copies a I Q e ≤ H^2

theorem light_sub : light a I Q E H ⊆ E := filter_subset ..

theorem price (a : Scene S P D) (b : Table I R n q) (Q : ℕ × ℂ → Coeff) (e : ℕ × ℂ) :
    b.mult e ^ 5 * copies a I Q e ≤ width a b Q e ^ 4 := by
  rw [show width a b Q e ^ 4 = (width a b Q e)^3*width a b Q e by ring]
  exact Nat.mul_le_mul ((charge_spec _).trans (Nat.pow_le_pow_left (Nat.le_add_left ..) _))
    (Nat.le_add_right ..)

include p

theorem copies_sum : (∑ e ∈ E, copies a I Q e) ≤ 16*I.card^2 := by
  simp only [copies,sum_add_distrib,sum_const,smul_eq_mul]
  linarith only [p.support_total,b.total_count p.events]

theorem cost_sum (hH : H^2 ≤ I.card) :
    (∑ e ∈ light a I Q E H, width a b Q e) ≤ 18576*I.card^2 := by
  apply le_trans (sum_le_sum_of_subset (light_sub (a := a) (I := I) (Q := Q) (E := E) (H := H)))
  simp only [width,sum_add_distrib]
  have h := (sum_le_sum_of_subset (f := fun e => charge (b.mult e)) p.events).trans (b.moment hH)
  linarith only [p.copies_sum,h]

theorem cost_fiber (hi : i ∈ I) (hh : 1 ≤ H) :
    ∑ e ∈ fiber E i, width a b Q e ≤ 18*H*I.card := by
  simp only [width,copies,sum_add_distrib,sum_const,smul_eq_mul]
  linarith only [b.fiber_charge p.events i,p.support_row hi,b.fiber_count p.events i,
    Nat.mul_le_mul_right I.card hh]

theorem cost_point (he : e ∈ light a I Q E H) : width a b Q e ≤ 2*H^2 := by
  have hm := (b.event.mp (p.events (light_sub he))).2.2.2.2
  unfold width
  rw [two_mul]
  exact Nat.add_le_add (mem_filter.mp he).2 ((charge_small _).trans (Nat.pow_le_pow_left hm.le _))

theorem cost_near (he : e ∈ light a I Q E H) (hh : 1 ≤ H)
    (h₁ : 4*H^4 ≤ k) (h₂ : 432*H*I.card ≤ k) :
    2*(∑ f ∈ neighbours (light a I Q E H) Q A e, width a b Q f) ≤ k := by
  let L := light a I Q E H
  let F := neighbours L Q A e
  have hf : F ⊆ E := (filter_subset ..).trans light_sub
  by_cases hg : General (locus P (Q e))
  · have hx := p.ordinary (light_sub he) (show L ⊆ E from light_sub) hg
    have hy : F.card ≤ H^2 := hx.trans ((Nat.le_add_right _ 12).trans (mem_filter.mp he).2)
    have hz := sum_le_card_nsmul F _ _ (fun f hf => p.cost_point (mem_filter.mp hf).1)
    rw [smul_eq_mul] at hz
    change 2*(∑ f ∈ F, width a b Q f) ≤ k
    linarith only [hz,h₁,Nat.mul_le_mul_right (2*H^2) hy]
  have hu (f) (h : f ∈ F) := p.special (light_sub he) (show L ⊆ E from light_sub) h
  have hv (i) (hi : i ∈ a.touch I (Q e)) :
      (∑ f ∈ fiber F i, width a b Q f) ≤ 18*H*I.card :=
    (sum_le_sum_of_subset (filter_subset_filter _ hf)).trans (p.cost_fiber (mem_filter.mp hi).1 hh)
  change 2*(∑ f ∈ F, width a b Q f) ≤ k
  rw [rowsum hu]
  have hw := sum_le_card_nsmul _ _ _ hv
  rw [smul_eq_mul] at hw
  have hx := a.touching p.rows (p.nz _ (light_sub he)) hg
  linarith only [hw,h₂,Nat.mul_le_mul_right (18*H*I.card) hx]

end Pull

end Scene

end Views

end Directions
