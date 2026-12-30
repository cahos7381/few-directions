/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixTwo

/-!
# A counterexample descends to a single prime and may be made invariant by inversion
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

variable {m p n k : ℕ} {r a : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}

theorem coprime_one (hc : p.Coprime n) (ha : a^p=1) (hb : a^n=1) : a=1 := by
  have ho : orderOf a∣1 := hc ▸ Nat.dvd_gcd
    (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)
  simpa using ((IsPrimitiveRoot.orderOf a).pow_eq_one_iff_dvd 1).mpr ho

theorem Bad.reduce (hp : p.Prime) (hn : 0<n) (hc : p.Coprime n)
    (hr : r^(p^(k+1))=1) (b : Bad T X (p^(k+1)*n) r) :
    IsPrimitiveRoot r p ∧ ∃ U : Finset ι, ∃ Y : ι → ℂ, Bad U Y (p*n) r := by
  induction k generalizing T X with
  | zero =>
    refine ⟨by simpa using prime_root (k:=0) hp hr (by simpa using b.ne),T,X,?_⟩
    simpa using b
  | succ k ih =>
    let d := p^(k+1)*n
    have hd : p∣d := by
      unfold d
      rw [pow_succ',mul_assoc]
      exact dvd_mul_right _ _
    have hd' : 0<d := mul_pos (pow_pos hp.pos _) hn
    have b' : Bad T X (p*d) r := by
      rw [pow_succ' p (k+1),mul_assoc] at b
      exact b
    by_cases he : r^d=1
    · have hq : r^(p^(k+1))=1 := coprime_one hc
        (by rw [←pow_mul,←pow_succ];exact hr) (by rw [←pow_mul];exact he)
      obtain ⟨Y,U,hb⟩ := b'.drop hp hd he hq ⟨n,rfl,hc⟩
      exact ih hq hb
    have hs : IsPrimitiveRoot (r^d) p := by
      simpa using prime_root (r:=r^d) (k:=0) hp (by rw [zero_add,pow_one,←pow_mul,mul_comm,b'.phase])
        (by simpa using he)
    exact (b'.no_high hp hd' hd hs).elim

theorem Bad.base (b : Bad T X m r) :
    ∃ p n : ℕ, p.Prime ∧ Odd p ∧ Odd n ∧ p.Coprime n ∧ IsPrimitiveRoot r p ∧
      ∃ U : Finset ι, ∃ Y : ι → ℂ, Bad U Y (p*n) r := by
  obtain ⟨p,k,n,hp,ho,hn,hc,rfl,hr⟩ := b.prime
  exact ⟨p,n,hp,ho,b.odd.of_dvd_nat (dvd_mul_left _ _),hc,b.reduce hp hn hc hr⟩

structure Inverts (σ : ℂ ≃+* ℂ) (p n : ℕ) : Prop where
  invert : ∀ z : ℂ,z^p=1 → σ z=z⁻¹
  fixed : ∀ z : ℂ,z^n=1 → σ z=z

theorem inverting (hp : p.Prime) (hn : 0<n) (hc : p.Coprime n) :
    ∃ σ : ℂ ≃+* ℂ, Inverts σ p n := by
  have he : (p-1).Coprime p := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by have := hp.one_lt;omega)
      (Nat.sub_lt hp.pos (by decide)))).symm
  obtain ⟨σ,hσ,hσ'⟩ := joint hp.pos hn hc he (Nat.coprime_one_left _)
  refine ⟨σ,fun z hz => ?_,fun z hz => (hσ' z hz).trans (pow_one _)⟩
  have hn := unit_ne (root_unit hp.pos hz)
  apply mul_right_cancel₀ hn
  rw [hσ z hz,inv_mul_cancel₀ hn,←pow_succ,Nat.sub_add_cancel hp.pos,hz]

theorem Bad.invariant (b : Bad T X (p*n) r) (hp : p.Prime) (hc : p.Coprime n)
    (hr : IsPrimitiveRoot r p) {σ : ℂ ≃+* ℂ} (hs : Inverts σ p n) :
    ∃ Y : ι → ℂ, Bad T Y (p*n) r ∧ σ (∑ i∈T,Y i)=∑ i∈T,Y i := by
  have hi : Inertia σ (p*n) r := by
    intro z hz
    have h : (σ z/z)^p=1 := by
      rw [div_pow,←map_pow,hs.fixed (z^p) (by rw [←pow_mul,hz]),
        div_self (pow_ne_zero _ (unit_ne (root_unit b.pos hz)))]
    let : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨j,_,hj⟩ := hr.eq_pow_of_pow_eq_one h
    exact ⟨j,by rw [hj,mul_div_cancel₀ _ (unit_ne (root_unit b.pos hz))]⟩
  have he : σ ((1-r)*conj (1-r))=(1-r)*conj (1-r) := by
    rw [complementary (root_unit b.pos b.phase),map_sub,map_sub,map_ofNat,
      map_conj b.pos (mem_cyc b.pos b.phase),hs.invert _ hr.pow_eq_one,
      Complex.inv_eq_conj (root_unit b.pos b.phase),starRingEnd_self_apply]
    ring
  obtain ⟨e,he₁,he₂⟩ := b.inertia hc rfl hr.pow_eq_one σ hi he
  obtain ⟨k,hk⟩ := b.odd.of_dvd_nat (dvd_mul_right p n)
  let u := e^(k+1)
  have hu : u^p=1 := by unfold u;rw [←pow_mul,mul_comm,pow_mul,he₁,one_pow]
  have hq : u^2=e := by
    unfold u
    rw [←pow_mul,show (k+1)*2=p+1 by omega,pow_succ,he₁,one_mul]
  refine ⟨_,b.rotate (show u^(p*n)=1 by rw [pow_mul,hu,one_pow]),?_⟩
  rw [←mul_sum,map_mul,he₂,hs.invert _ hu,←hq,sq,←mul_assoc,
    inv_mul_cancel_left₀ (unit_ne (root_unit hp.pos hu))]

end Six
end Fu

end Directions.BandGap.Lift
