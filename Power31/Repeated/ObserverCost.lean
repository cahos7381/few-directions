/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverCapture

/-!
# Bounds for omitted observations in a moving window
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring Angles Angles.Repeated

variable {B : ℝ} {P : ℕ → Finset ℂ} {h : Boards P B} {x : State B}
  {p : ℕ → ℕ} {w : ℕ → Tail.Window} {z u : ℤ → ℝ} {g : ℕ → ℝ}
  {S : ℕ → Sheet B} {i k l j d : ℤ}
  {D L N T H K C a R m q I b : ℕ} {A : ℝ} {M : ℕ} {Q : ℤ → ℂ}


def price (C M : ℕ) : ℕ := 60*(2*C+3)^2*(M+1)^2

theorem misses_cost (hq : Set.InjOn Q (Tail.axis ((C+1)*T) : Set ℤ))
    (hR : 0 < R*m) (hr : R*m ≤ T) (ht : M+1 ≤ T) :
    R * (miss x Q A L a ((C+1)*T) T R m (T/(M+1)) d).card ≤ price C M * T^2 := by
  have hT : 0 < T := hR.trans_le hr
  let J := T / (M+1)
  let F := miss x Q A L a ((C+1)*T) T R m J d
  have hJ : 0 < J := Nat.div_pos ht (by omega)
  have h₁ : T ≤ 2*(M+1)*J := calc
    _ ≤ (M+1)*(J+1) := (Nat.lt_mul_div_succ T (Nat.succ_pos M)).le
    _ ≤ (M+1)*(2*J) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have h₂ : (Tail.axis ((C+1)*T)).card ≤ (2*C+3)*T := by
    rw [Tail.size_axis]
    nlinarith only [hT]
  have h₃ : (Tail.axis T).card ≤ 3*T := by rw [Tail.size_axis]; omega
  have h₄ : R*m*(Tail.axis (T/(R*m)+1)).card ≤ 5*T := by
    rw [Tail.size_axis]
    nlinarith only [hr,Nat.mul_div_le T (R*m)]
  have h₅ : F.card * J^2 ≤ (Tail.axis ((C+1)*T)).card^2 *
      (m * ((Tail.axis T).card * (Tail.axis (T/(R*m)+1)).card)) := misses_bound hq hR
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hT 2)
  calc
    R * F.card * T^2 ≤ R * F.card * (2*(M+1)*J)^2 := by gcongr
    _ = R * (2*(M+1))^2 * (F.card*J^2) := by ring
    _ ≤ R * (2*(M+1))^2 * ((Tail.axis ((C+1)*T)).card^2 *
        (m * ((Tail.axis T).card * (Tail.axis (T/(R*m)+1)).card))) :=
      Nat.mul_le_mul_left _ h₅
    _ = (2*(M+1))^2 * (Tail.axis ((C+1)*T)).card^2 *
        (Tail.axis T).card * (R*m*(Tail.axis (T/(R*m)+1)).card) := by ring
    _ ≤ (2*(M+1))^2 * ((2*C+3)*T)^2 * (3*T) * (5*T) := by gcongr
    _ = price C M * T^2 * T^2 := by unfold price; ring

theorem misses_cheap (hq : Set.InjOn Q (Tail.axis ((C+1)*T) : Set ℤ))
    (hR : 0 < R*m) (hr : R*m ≤ T) (ht : M+1 ≤ T)
    (hprice : q * price C M < R) :
    q * (miss x Q A L a ((C+1)*T) T R m (T/(M+1)) d).card < T^2 := by
  apply Nat.lt_of_mul_lt_mul_left
  let F := miss x Q A L a ((C+1)*T) T R m (T/(M+1)) d
  calc
    R * (q * F.card) = q * (R * F.card) := mul_left_comm ..
    _ ≤ q * (price C M * T^2) := Nat.mul_le_mul_left _ (misses_cost hq hR hr ht)
    _ = q * price C M * T^2 := (mul_assoc ..).symm
    _ < R * T^2 := Nat.mul_lt_mul_of_pos_right hprice (pow_pos (hR.trans_le hr) 2)

theorem tracks_count {φ : ℕ → ℕ} {ν : ProbabilityMeasure (State B)}
    (e : Weak h φ ν) (hs : SlowLines P D) (ho : ObserverBounds P)
    (q L C : ℕ) (hA : 8 ≤ A) (ha : 0 < a) (d : ℤ) :
    ∀ᵐ x ∂(ν : Measure (State B)),
      (system B).Three x → ¬Injective ((system B).speed x) →
      ∀ᶠ T in atTop, q * (tracks x A L a ((C+1)*T) T d).card < T^2 := by
  let r := 3*q
  filter_upwards [e.paired_rows hs,e.deep,e.valid,e.regular,ready_often e hs ho r L a hA]
    with x hpair hd hv hreg hgood hthree hdup
  obtain ⟨H,M,hM,hpaired⟩ := hpair hdup L C r
  obtain ⟨R,hR,m,hm,hready⟩ := hgood (r*price C M + 1)
  have hr : 0 < R := by omega
  filter_upwards [eventually_ge_atTop (M+1),eventually_ge_atTop (R*m),hpaired 1]
    with T hT hT' hpaired
  have ht : 0 < T := by omega
  let J := T/(M+1)
  have hJ : M*J < T := by
    have hj : 0 < J := Nat.div_pos hT (by omega)
    have h₁ : (M+1)*J ≤ T := Nat.mul_div_le T (M+1)
    rw [add_mul,one_mul] at h₁
    omega
  obtain ⟨I,hI⟩ := covers_exists x ((C+1)*T) T H
  obtain ⟨b,p,w,z,u,g,htrial⟩ := trial_exists hready hd hv hreg hthree I
  have hcount := htrial.count hs ha hr hm hI ht 1 M J d
  have hunpair := hpaired hJ htrial.data
  obtain ⟨n,htotal,hup,hinj⟩ := (hcount.and (hunpair.and
    (injective_read htrial.data ((C+1)*T)))).exists
  have hmiss := misses_cheap (x:=x) (A:=A) (L:=L) (a:=a) (d:=d) (q:=r)
    hinj (Nat.mul_pos hr hm) hT' hT (by omega)
  dsimp only [r,J] at htotal hup hmiss
  linarith only [htotal,hup,hmiss]

end Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated
