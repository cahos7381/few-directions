/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixFourier
public import Frontier.Torsion.FuSixMove

/-!
# Cyclotomic shifts and their eigenvalues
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

variable {p n k : ℕ} {r x ζ : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}

theorem primitive_step (hn : 0<n) (hz : IsPrimitiveRoot ζ (p*n)) :
    IsPrimitiveRoot (ζ^n) p := by
  have h := hz.pow_of_dvd hn.ne' (dvd_mul_left n p)
  rwa [Nat.mul_div_cancel _ hn] at h

theorem power_of (hp : p.Prime) (hr : r^(p^k)=1) (he : r≠1)
    (hx : x^p=1) : ∃ i : ℕ, x=r^i := by
  have ho := orderOf_dvd_of_pow_eq_one hr
  have hd : p∣orderOf r := by
    obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow hp).mp ho
    obtain _|i := a
    · have h := pow_orderOf_eq_one r
      rw [ha,pow_zero,pow_one] at h
      exact (he h).elim
    rw [ha,pow_succ]
    exact dvd_mul_left _ _
  let : NeZero (orderOf r) := ⟨(Nat.pos_of_dvd_of_pos ho (pow_pos hp.pos _)).ne'⟩
  obtain ⟨d,hd⟩ := hd
  obtain ⟨i,_,hi⟩ := (IsPrimitiveRoot.orderOf r).eq_pow_of_pow_eq_one
    (show x^orderOf r=1 by rw [hd,pow_mul,hx,one_pow])
  exact ⟨i,hi.symm⟩

theorem shift_action (hp : 0<p) (hn : 0<n) (hd : p∣n) :
    ∃ σ : ℂ ≃+* ℂ, ∀ z : ℂ, z^(p*n)=1 → σ z=z*z^n := by
  have hc : (1+n).Coprime n := Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
  obtain ⟨σ,hσ⟩ := powers (mul_pos hp hn) ((Nat.Coprime.of_dvd_right hd hc).mul_right hc)
  exact ⟨σ,fun z hz => by rw [hσ z hz,pow_add,pow_one]⟩

def Shift (σ : ℂ ≃+* ℂ) (p n : ℕ) : Prop :=
  ∀ z : ℂ, z^(p*n)=1 → σ z=z*z^n

namespace Shift
variable {σ : ℂ ≃+* ℂ} (d : Shift σ p n)
include d

theorem fixed (hx : x^n=1) : σ x=x := by
  rw [d x (by rw [mul_comm,pow_mul,hx,one_pow]),hx,mul_one]

theorem fixes (hd : p∣n) (hx : x^(p*n)=1) : σ (x^n)=x^n := by
  have he : (x^n)^p=1 := by rw [←pow_mul,mul_comm,hx]
  obtain ⟨k,hk⟩ := hd
  exact d.fixed (by rw [show (x^n)^n=((x^n)^p)^k by rw [←pow_mul (x^n) p k,←hk],he,one_pow])

theorem inertia (hp : p.Prime) (hr : r^(p^k)=1) (he : r≠1) :
    Inertia σ (p*n) r := by
  intro z hz
  obtain ⟨i,hi⟩ := power_of hp hr he (show (z^n)^p=1 by rw [←pow_mul,mul_comm,hz])
  exact ⟨i,by rw [d z hz,hi]⟩

theorem iter (hd : p∣n) (hx : ∀ i∈T, (X i)^(p*n)=1)
    (he : x^(p*n)=1) (hs : σ (∑ i∈T,X i)=x*(∑ i∈T,X i)) (k : ℕ) :
    (∑ i∈T, X i*((X i)^n)^k) = x^k*(x^n)^(∑ j∈range k,j)*(∑ i∈T,X i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = σ (∑ i∈T, X i*((X i)^n)^k) := by
        rw [map_sum]
        apply sum_congr rfl
        intro i hi
        rw [map_mul,map_pow,d.fixes hd (hx i hi),d _ (hx i hi),pow_succ]
        ring
      _ = _ := by
        rw [ih,map_mul,map_mul,hs,map_pow,map_pow,d.fixes hd he,d _ he,
          sum_range_succ,pow_add,pow_succ,mul_pow]
        ring

theorem eigen (ho : Odd p) (hd : p∣n) (hx : ∀ i∈T, (X i)^(p*n)=1)
    (he : x^(p*n)=1) (hs : σ (∑ i∈T,X i)=x*(∑ i∈T,X i)) (hn : ∑ i∈T,X i≠0) :
    x^p=1 := by
  have hh := d.iter hd hx he hs p
  have hq : ∑ i∈T, X i*((X i)^n)^p=∑ i∈T,X i := by
    apply sum_congr rfl
    intro i hi
    rw [←pow_mul,mul_comm n,hx _ hi,mul_one]
  have hp : p∣∑ j∈range p,j := by
    apply (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_right
    rw [sum_range_id_mul_two]
    exact dvd_mul_right _ _
  obtain ⟨j,hj⟩ := hp
  have hw : (x^n)^p=1 := by rw [←pow_mul,mul_comm,he]
  rw [hq,hj,pow_mul (x^n),hw,one_pow,mul_one] at hh
  exact mul_right_cancel₀ hn (hh.symm.trans (one_mul _).symm)

end Shift
end Six
end Fu

end Directions.BandGap.Lift
