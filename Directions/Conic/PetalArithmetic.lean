module

public import Directions.Conic.PetalBuild

/-!
# Removing the auxiliary deletion parameter
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


theorem counts_of_factor (hm : m=(2*k-1)*h) (hk : 2≤k)
    (hl : m+5≤2*n) (hb : 2*n≤m+h) : Counts n m h k (k*h-n) := by
  have he : m+h=2*(k*h) := by
    rw [hm,Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega)),mul_assoc]
  exact ⟨by omega,hk,by omega,hm,by omega⟩

theorem counts_of_odd (ho : Odd j) (hj : 3≤j) (hm : m=j*h)
    (hl : m+5≤2*n) (hb : 2*n≤m+h) : ∃ k r, Counts n m h k r := by
  obtain ⟨a,ha⟩ := ho
  exact ⟨a+1,_,counts_of_factor (by rwa [show 2*(a+1)-1=j by omega]) (by omega) hl hb⟩

theorem Counts.odd_factor (hc : Counts n m h k r) :
    ∃ j, 3≤j ∧ Odd j ∧ m=j*h ∧ 2*n≤m+h := by
  obtain ⟨-,hk,_,hm,_⟩ := hc
  exact ⟨2*k-1,by omega,⟨k-1,by omega⟩,hm,by omega⟩

theorem Counts.prime (hc : Counts n m h k r) :
    ∃ p, Nat.Prime p ∧ Odd p ∧ p∣m ∧ 2*n≤m+m/p := by
  obtain ⟨j,hj,ho,he,hw⟩ := hc.odd_factor
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show j≠1 by omega)
  have hl := Nat.le_of_dvd (by omega : 0<j) hd
  have hh : h≤m/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [he,mul_comm];exact Nat.mul_le_mul_right _ hl)
  exact ⟨p,hp,ho.of_dvd_nat hd,hd.trans (he ▸ dvd_mul_right j h),by omega⟩

theorem of_prime (hl : m+5≤2*n) (hp : Nat.Prime j) (ho : Odd j)
    (hd : j∣m) (hb : 2*n≤m+m/j) : ∃ k r, Counts n m (m/j) k r := by
  have := hp.two_le
  rw [Nat.odd_iff] at ho
  exact counts_of_odd (Nat.odd_iff.mpr ho) (by omega) (Nat.mul_div_cancel' hd).symm hl hb

end Turn.Petals

end Directions
