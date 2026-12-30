module

public import Lift30.Background.Results.JamisonLayerBudget
public import Directions.Arithmetic.CoronaExtend

/-!
# The obstruction disappears precisely at a Mersenne prime plus two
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


def Dyadic (n : ℕ) := ∃ a : ℕ, n=2^a

def MersenneCase (n : ℕ) := Dyadic (n-1) ∧ Nat.Prime (n-2)

theorem odd_exclusion (hd : Dyadic n) (ho : Odd r) (hr : r∣n) : r=1 := by
  obtain ⟨a,rfl⟩ := hd
  obtain ⟨b,-,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hr
  cases b with
  | zero => rfl
  | succ b =>
    rw [pow_succ] at ho
    have := ho.of_dvd_nat (dvd_mul_left ..)
    rw [Nat.odd_iff] at this
    omega

theorem dyadic_iff (hn : 0<n) :
    Dyadic n ↔ ¬∃ r, 1<r ∧ Odd r ∧ r∣n := by
  refine ⟨fun hd => ?_,fun he => ?_⟩
  · rintro ⟨r,hr,ho,hv⟩
    exact hr.ne' (odd_exclusion hd ho hv)
  obtain ⟨a,r,ho,hr⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have he' : ¬1<r := fun h => he ⟨_,h,ho,hr ▸ dvd_mul_left ..⟩
  have := Nat.odd_iff.mp ho
  exact ⟨a,by rwa [show r=1 by omega,mul_one] at hr⟩

theorem no_twin (hn : 5≤n) (hd : Dyadic (n-1)) (ht : TwinBranch n N) : False := by
  rcases ht with he|⟨h,k,-,-,hm,-,-,r,hr,ho,hv⟩
  · have hl : Odd (n-1) := by rw [Nat.odd_iff];rw [Nat.even_iff] at he;omega
    have := odd_exclusion hd hl (dvd_refl _)
    omega
  have hx : Dyadic (2*(n-1)) := by
    obtain ⟨a,ha⟩ := hd
    exact ⟨a+1,by rw [ha,pow_succ']⟩
  have hd' : h∣2*(n-1) :=
    (show 2*(n-1)=(2*k-1)*h by omega).symm ▸ dvd_mul_left _ _
  exact hr.ne' (odd_exclusion hx ho (hv.trans hd'))

theorem smaller_factor (hk : 2≤k) (hh : 4≤h) (hm : (2*k-1)*h+4=2*n) :
    ∃ r, 1<r ∧ r<n-2 ∧ r∣n-2 ∧ h=2*r := by
  have he : Even ((2*k-1)*h) := ⟨n-2,by omega⟩
  have hh' := (Nat.even_mul.mp he).resolve_left
    (show ¬Even (2*k-1) by rw [Nat.even_iff];omega)
  obtain ⟨r,hr⟩ := hh'
  rw [hr,mul_add] at hm
  have hv : n-2=(2*k-1)*r := by omega
  have := Nat.mul_le_mul_right r (show 2≤2*k-1 by omega)
  exact ⟨_,by omega,by omega,hv.symm ▸ dvd_mul_left ..,by omega⟩

theorem no_full (hp : Nat.Prime (n-2)) (ht : FullBranch n N) : False := by
  obtain ⟨_,_,hk,hh,hm,-⟩ := ht
  obtain ⟨r,hr,hl,hd,-⟩ := smaller_factor hk hh hm
  exact hr.ne' ((Nat.prime_def_lt.mp hp).2 r hl hd)

theorem rigid (he : OnEllipse P) (hn : 5≤P.card) (hm : (lines P).card+4=2*P.card)
    (hc : MersenneCase P.card) : FitsOrder P (lines P).card := by
  by_contra hf
  obtain ⟨F,A,H,X,hF,h₁,f|s⟩ := dichotomy he hn hm hf
  · obtain ⟨-,hk,-,hh,hv⟩ := f.counts
    exact no_full (N:=H.card) hc.2 ⟨_,_,hk,by omega,by rw [←hh,hm],dvd_refl _⟩
  have ha : P.card=A.card := by
    rw [←card_image_of_injective P F.injective,hF,card_coords]
  apply no_twin (N:=H.card) hn hc.1
  rw [ha]
  rcases (show 2≤H.card by have := s.gap_exact;omega).eq_or_lt with h|h
  · exact .inl (s.small_even h.symm)
  exact .inr ⟨_,_,s.lower,s.even,by rw [←s.factor,s.size_full],dvd_refl _,fun _ => rfl,s.odd_factor h⟩

end Turn.Critical

end Directions
