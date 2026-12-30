module

public import Lift30.Background.Groups.BoundedCoverCongruent

/-!
# Excluding the last cyclic equality cases
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates Turn Turn.Shapes
variable {A B H U : Finset ℂˣ} {x y z p : ℂˣ} {P : Finset ℂ}
  {k a b n m N u v w h t l i j : ℕ}
theorem power_inj (hp : 0<N) (hl : Nat.Coprime l N) :
    Set.InjOn (fun x : ℂˣ => x^l) (↑(cyc N)) := by
  intro x hx y hy he
  change x^l=y^l at he
  have hv : orderOf (x/y)∣l := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [div_pow,he,div_self'])
  have hw : orderOf (x/y)∣N := orderOf_dvd_iff_pow_eq_one.mpr
    ((cyc_mem hp).mp ((cyc_group hp).div_mem hx hy))
  have hh := Nat.dvd_gcd hv hw
  rw [hl.gcd_eq_one,Nat.dvd_one] at hh
  exact div_eq_one.mp (orderOf_eq_one_iff.mp hh)

theorem cyclic_exclude (bnd : Critical A (parityCost N)) (hp : 0<N)
    (he : restricted A=cyc N) (hd : 3≤lost A) : False := by
  obtain ⟨B,f,-,hB⟩ := bnd.normalize hd
  have hr := hB.trans he
  have hi : CubeInj B := by
    rw [CubeInj,hr]
    exact power_inj hp (Nat.prime_three.coprime_iff_not_dvd.mpr (f.no_three hp hr))
  unfold parityCost at f
  split at f
  · rename_i ho
    have hs : SqInj B := by
      rw [SqInj,hr]
      simpa only [sq] using power_inj hp (Nat.coprime_two_left.mpr ho)
    exact odd_exclusion f hs hi (f.odd_mod hp hr)
  rename_i ho
  obtain ⟨h,hh⟩ := Nat.not_odd_iff_even.mp ho
  rw [←two_mul] at hh
  have ht : 0<h := by omega
  exact even_exclusion f hi (f.even_mod ht (hr.trans (congrArg cyc hh)))

theorem last (bnd : Full A (parityCost N)) (hp : 0<N) (he : restricted A=cyc N)
    (hn : 8≤A.card) : A.card≤2*lost A+2 := by
  have hl := bnd.limit
  have hv := budget A
  rw [he,cyc_card hp] at hv
  have hk := bnd.parity
  by_contra! ha
  have hs : A.card=2*lost A+2+parityCost N := by
    by_contra! hh
    have hh' : A.card=2*lost A+3 := by omega
    have hv' : N=2*(lost A*lost A+2*lost A+1)+1 := by nlinarith [congrArg (·^2) hh']
    have ho : Odd N := ⟨_,hv'⟩
    rw [parityCost,ite_eq_left ho] at hh
    omega
  have hc : Critical A (parityCost N) := ⟨bnd,hs⟩
  by_cases hd : 3≤lost A
  · exact cyclic_exclude hc hp he hd
  have he' : parityCost N=2 := by omega
  have hw : lost A=2 := by omega
  have ht : A.card=8 := by omega
  rw [hw,ht] at hv
  rw [he'] at hc
  exact eight hc (by rwa [show N=26 by omega] at he) hw

end Pressure.Cover

end Directions
