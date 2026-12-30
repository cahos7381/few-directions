/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixData

/-!
# A denominator of a counterexample is supported over one odd prime
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
namespace Six
open _root_.Directions.Torsion IntermediateField
open scoped ComplexConjugate

open HalfFan.Residue
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {m n p k d : ℕ} {r x : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}

theorem val_unit (v : Valuation ℂ Γ) (hm : 0<m) (hx : x^m=1) : v x=1 :=
  valroot v hm ((mem_roots hm).mpr hx)

theorem coprime_kill (hn : 0<n) (hco : p.Coprime n) (hv : v (p:ℂ)<1)
    (hx : x^(m*n)=1) (he : v (x-1)<1) (hm : 0<m) : x^m=1 := by
  by_contra h
  have hd : x^m∈Directions.roots n := (mem_roots hn).mpr (by rw [←pow_mul,hx])
  exact hv.ne (coprime_unit hco (kernel_order hn hd h
    (vpower (val_unit v (mul_pos hm hn) hx) he m)))

theorem prime_factor (hd : 0<d) (he : IsPrimitiveRoot r d) (hv : v (r-1)<1)
    (hp : p.Prime) (hpd : p∣d) : v (p:ℂ)<1 := by
  have hz : 0<d/p := Nat.div_pos (Nat.le_of_dvd hd hpd) hp.pos
  have ha : IsPrimitiveRoot (r^(d/p)) p := by
    have hh := he.pow_of_dvd hz.ne' (Nat.div_dvd_of_dvd hpd)
    have hr : d/(d/p)=p := by
      calc
        d/(d/p) = ((d/p)*p)/(d/p) := congrArg (·/(d/p)) (Nat.div_mul_cancel hpd).symm
        _ = p := Nat.mul_div_cancel_left _ hz
    rwa [hr] at hh
  exact kernel_order hp.pos ((mem_roots hp.pos).mpr ha.pow_eq_one) (ha.ne_one hp.one_lt)
    (vpower (val_unit v hd he.pow_eq_one) hv _)

theorem prime_root (hp : p.Prime) (he : r^(p^(k+1))=1) (hn : r^(p^k)≠1) :
    IsPrimitiveRoot r (p^(k+1)) := by
  obtain ⟨j,hj,hq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one he)
  have hj' : j=k+1 := by
    by_contra! h
    exact hn (((IsPrimitiveRoot.orderOf r).pow_eq_one_iff_dvd _).mpr
      (hq ▸ pow_dvd_pow p (show j≤k by omega)))
  rw [hj'] at hq
  exact hq ▸ IsPrimitiveRoot.orderOf r

namespace Bad
variable (b : Bad T X m r)
include b

theorem place : ∃ V : ValuationSubring ℂ,
    V.valuation (1-r)<V.valuation (∑ i∈T,X i) ∧ V.valuation (r-1)<1 := by
  obtain ⟨V,hv⟩ := finite_place b.nonintegral
  have hn : 0<V.valuation (1-r) := pos_iff_ne_zero.mpr
    (by simpa only [ne_eq,map_eq_zero] using sub_ne_zero.mpr b.ne.symm)
  rw [map_div₀,one_lt_div₀ hn] at hv
  refine ⟨V,hv,?_⟩
  rw [V.valuation.map_sub_swap]
  exact hv.trans_le (V.valuation.map_sum_le fun i hi => (val_unit _ b.pos (b.roots i hi)).le)

theorem prime : ∃ p k n : ℕ, p.Prime ∧ Odd p ∧ 0<n ∧ p.Coprime n ∧
    m=p^(k+1)*n ∧ r^(p^(k+1))=1 := by
  obtain ⟨V,_,hv⟩ := b.place
  have hd := orderOf_dvd_of_pow_eq_one b.phase
  have hd' := Nat.pos_of_dvd_of_pos hd b.pos
  have hp := Nat.minFac_prime (show orderOf r ≠ 1 by
    intro h
    have h₁ := pow_orderOf_eq_one r
    rw [h,pow_one] at h₁
    exact b.ne h₁)
  have hpd := Nat.minFac_dvd (orderOf r)
  have hpm := hpd.trans hd
  have hq := prime_factor hd' (IsPrimitiveRoot.orderOf r) hv hp hpd
  obtain ⟨j,n,hco,hj⟩ := Nat.exists_eq_pow_mul_and_not_dvd b.pos.ne' _ hp.ne_one
  have hn : 0<n := Nat.pos_of_dvd_of_pos (hj ▸ dvd_mul_left n _) b.pos
  obtain _|k := j
  · rw [pow_zero,one_mul] at hj
    exact (hco (hj ▸ hpm)).elim
  exact ⟨_,k,n,hp,b.odd.of_dvd_nat hpm,hn,hp.coprime_iff_not_dvd.mpr hco,hj,
    coprime_kill hn (hp.coprime_iff_not_dvd.mpr hco) hq
      (by rw [←hj];exact b.phase) hv (pow_pos hp.pos _)⟩

end Bad
end Six
end Fu

end Directions.BandGap.Lift
