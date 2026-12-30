module

public import Lift30.Background.Orders.CoronaMersenne

/-!
# The smallest possible containing order strictly above the direction count
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Critical

open scoped Classical Pointwise
open Wiring Turn Phase Signed Turn.Petals Turn.Shapes
variable {P Q S V R : Finset ℂ} {F L : PlaneMap}
    {A B C X Y H U W T : Finset ℂˣ} {x y z p q a b c d w v t u : ℂˣ}
    {g α β : ℂ} {i j k l h n m N r : ℕ}


theorem forced_odd (hn : 5≤n) (hd : Dyadic (n-1)) : Odd (n-2) := by
  obtain ⟨a,ha⟩ := hd
  cases a with
  | zero => rw [pow_zero] at ha;omega
  | succ a =>
    rw [pow_succ] at ha
    rw [Nat.odd_iff]
    omega

theorem full_lower (hn : 5≤n) (hb : 2*n≤N+2) (ht : FullBranch n N) :
    2*n-4+2*(n-2).minFac ≤ N := by
  obtain ⟨h,k,hk,hh,hm,hd⟩ := ht
  obtain ⟨r,hr,-,hv,he⟩ := smaller_factor hk hh hm
  have hw : h∣N-(2*k-1)*h := Nat.dvd_sub hd (dvd_mul_left ..)
  have := Nat.le_of_dvd (show 0<N-(2*k-1)*h by omega) hw
  have := Nat.minFac_le_of_dvd hr hv
  omega

theorem full_exists (hn : 5≤n) (ho : Odd (n-2)) (hp : ¬Nat.Prime (n-2)) :
    FullBranch n (2*n-4+2*(n-2).minFac) := by
  let r := (n-2).minFac
  have hr : Nat.Prime r := Nat.minFac_prime (by omega)
  have hl : r<n-2 := (Nat.minFac_le (by omega : 0<n-2)).lt_of_ne
    (fun h => hp (h ▸ hr))
  obtain ⟨j,hj⟩ : r∣n-2 := Nat.minFac_dvd _
  have h₀ : 1<j := by
    by_contra! he
    have := Nat.mul_le_mul_left r he
    omega
  have hv := ho.of_dvd_nat (show j∣n-2 by rw [hj];exact dvd_mul_left ..)
  obtain ⟨l,he⟩ := hv
  have hr' := hr.two_le
  have hm : (2*(l+1)-1)*(2*r)=2*n-4 := by
    rw [show 2*(l+1)-1=j by omega,mul_comm j,mul_assoc,←hj]
    omega
  exact ⟨2*r,l+1,by omega,by omega,by omega,dvd_add (hm ▸ dvd_mul_left ..) (dvd_refl _)⟩

theorem near (hn : 5≤n) : Feasible n (2*n-2) ↔ ¬Dyadic (n-1) := by
  constructor
  · intro he hd
    rcases he with h|⟨hb,-,hf|ht⟩
    · omega
    · have := full_lower hn hb hf
      have := (Nat.minFac_prime (by omega : n-2≠1)).two_le
      omega
    exact no_twin hn hd ht
  intro hd
  obtain ⟨r,hr,ho,hv⟩ := not_not.mp (mt (dyadic_iff (by omega : 0<n-1)).mpr hd)
  have he : Even (2*n-2) := ⟨n-1,by omega⟩
  refine .inr ⟨by omega,he,.inr (.inr ⟨2*n-2,1,le_rfl,he,by
    rw [show 2*1-1=1 by decide,one_mul];omega,dvd_refl _,fun _ => rfl,r,hr,ho,?_⟩)⟩
  rw [show 2*n-2=(n-1)+(n-1) by omega]
  exact dvd_add hv hv

def firstOrder (n : ℕ) := if Dyadic (n-1) then 2*n-4+2*(n-2).minFac else 2*n-2

theorem first (hn : 5≤n) (hc : ¬MersenneCase n) :
    2*n-4<firstOrder n ∧ Witness n (firstOrder n) ∧
      ∀ N, 2*n-4<N → Feasible n N → firstOrder n≤N := by
  unfold firstOrder
  split
  · rename_i hd
    have hp : ¬Nat.Prime (n-2) := fun h => hc ⟨hd,h⟩
    have := (Nat.minFac_prime (by omega : n-2≠1)).two_le
    refine ⟨by omega,full_realize hn (by omega) (full_exists hn (forced_odd hn hd) hp),?_⟩
    rintro N hN (h|⟨hb,-,hf|ht⟩)
    · omega
    · exact full_lower hn hb hf
    exact (no_twin hn hd ht).elim
  rename_i hd
  refine ⟨by omega,sufficient hn ((near hn).mpr hd),?_⟩
  rintro N hN (h|⟨hb,-,-⟩) <;> omega

theorem seven : Feasible 7 N ↔ N=10 ∨ N=12 := by
  constructor
  · rintro (h|⟨hb,-,hf|ht⟩)
    · omega
    · exact (no_full (by decide : Nat.Prime (7-2)) hf).elim
    rcases ht with he|⟨h,k,hk,he,hm,-,h₁,r,hr,ho,hv⟩
    · rw [Nat.even_iff] at he;omega
    have hd := (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp he) hv
    have hh : 0<h := Nat.pos_of_mul_pos_left (show 0<(2*k-1)*h by omega)
    have := Nat.le_of_dvd hh hd
    have := Nat.odd_iff.mp ho
    have h : k=1 := by
      by_contra hn
      have := Nat.mul_le_mul_right h (show 3≤2*k-1 by omega)
      omega
    have := h₁ h
    rw [h,show 2*1-1=1 by decide,one_mul] at hm
    omega
  rintro (rfl|rfl)
  · exact .inl rfl
  exact .inr ⟨by decide,by decide,.inr (.inr
    ⟨12,1,by decide,by decide,by decide,dvd_refl _,fun _ => rfl,3,by decide,by decide,by decide⟩)⟩

end Turn.Critical

end Directions
