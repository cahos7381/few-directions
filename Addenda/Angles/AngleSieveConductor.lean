module

public import Addenda.Angles.AngleSieveResidues

/-!
# A conductor controlled by the first subtraction threshold and the largest decrement
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
open AngleGrid AngleRay
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
variable {S B : Set ℕ} {h H T L : ℕ}

theorem rep_bound (hs : descends S H T) (ha : least S h N) (hh : 0<h) :
    N+T ≤ H+h*T :=
  (stair_bound hs ha).trans (Nat.add_le_add_left (Nat.mul_le_mul_right T (stair_limit S N hh)) _)

theorem rep_gap (he : u ≡ N [MOD h]) (hl : N<u) : N+h≤u := by
  have hv := (Nat.modEq_iff_dvd' hl.le).mp he.symm
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hv
  omega

theorem rep_small (hs : descends S H T) (ha : least S h u) (hh : 0<h) (ht : h≤T)
    (he : u ≡ N [MOD h]) (hl : H+(T-1)^2≤N) : u≤N := by
  have hk : H+(h-1)*(T-1)≤N := by
    rw [pow_two] at hl
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right ht 1)) _) hl
  have hb := rep_bound hs ha hh
  by_contra! hn
  have hw := rep_gap he hn
  cases h with
  | zero => omega
  | succ h =>
    cases T with
    | zero => omega
    | succ T =>
      simp only [Nat.succ_sub_one,Nat.succ_mul,Nat.mul_succ] at hk hb
      omega

theorem conductor (hs : descends S H T) (ha : closed S) (hd : spacing S d)
    (hh : 0<h) (ht : h≤T) (hu : shift S h) (hl : H+(T-1)^2≤N) :
    N∈S ↔ d∣N := by
  refine ⟨hd.2.2 _,fun hn => ?_⟩
  obtain ⟨v,hv,he⟩ := hd.hits ha hh hn
  obtain ⟨u,hb,hc⟩ := least.exists hv h
  have ht' := hc.trans he
  have hw := rep_small hs hb hh ht ht' hl
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hw).mp ht'
  have eq : N=u+k*h := by rw [mul_comm,←hk];omega
  rw [eq]
  exact hu.times k u hb.1

end AngleSieve

end Directions
