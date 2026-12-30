/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixDescend

/-!
# Parseval at a ramified step of the cyclotomic tower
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

variable {p n k : ℕ} {r z : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}

theorem action_pow (hp : p.Prime) (hn : 0<n) (hd : p∣n) (k : ℕ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ z : ℂ, z^(p*n)=1 → σ z=z*(z^n)^k := by
  have hc : (1+n*k).Coprime (n*k) := Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
  have hs := Nat.Coprime.of_dvd_right (dvd_mul_right n k) hc
  obtain ⟨σ,hσ⟩ := powers (mul_pos hp.pos hn) ((Nat.Coprime.of_dvd_right hd hs).mul_right hs)
  exact ⟨σ,fun z hz => by rw [hσ z hz,pow_add,pow_one,pow_mul]⟩

theorem Digits.ramified (d : Digits T X p n r) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ z : ℂ,z^(p*n)=1 → σ z=z*(z^n)^k) (hr : r^(p*n)=1) :
    σ (∑ i∈T,X i)=wave p (r^n) d.terms k := by
  rw [←d.sum_terms,map_sum,wave]
  apply sum_congr rfl
  intro j _
  have h : σ (d.sums j)=d.sums j := by
    rw [sums,map_sum]
    exact sum_congr rfl fun i hi => by
      have hh := d.root_of_mem hi
      rw [hσ _ (by rw [mul_comm p,pow_mul,hh,one_pow]),hh,one_pow,mul_one]
  rw [d.term,map_mul,h,map_pow,hσ _ hr,mul_pow,←pow_mul (r^n) k j,
    mul_comm k j,pow_mul (r^n) j k]
  ring

theorem complementary (hz : ‖z‖=1) : (1-z)*conj (1-z)=2-z-conj z := by
  rw [map_sub,map_one]
  linear_combination unit_conj hz

theorem Bad.high (b : Bad T X (p*n) r) (hp : p.Prime) (hn : 0<n) (hd : p∣n)
    (hr : IsPrimitiveRoot (r^n) p) (d : Digits T X p n r) :
    (∑ i∈range p,d.terms i*conj (d.terms i))=2 := by
  have hh (k : ℕ) : wave p (r^n) d.terms k*conj (wave p (r^n) d.terms k)
      = 2-r*(r^n)^k-conj (r*(r^n)^k) := by
    obtain ⟨σ,hσ⟩ := action_pow hp hn hd k
    rw [←d.ramified σ hσ b.phase,←map_conj b.pos (within b.pos b.roots),
      ←map_mul,b.eq,complementary (root_unit b.pos b.phase)]
    rw [map_sub,map_sub,map_ofNat,map_conj b.pos (mem_cyc b.pos b.phase),hσ _ b.phase]
  apply mul_left_cancel₀ (show (p:ℂ)≠0 by exact_mod_cast hp.ne_zero)
  rw [←parseval hp.pos hr,sum_congr rfl (fun k _ => hh k),sum_sub_distrib,sum_sub_distrib,
    ←map_sum,←mul_sum,geom hr.pow_eq_one (hr.ne_one hp.one_lt),mul_zero,map_zero,
    sub_zero,sub_zero,sum_const,card_range,nsmul_eq_mul]

end Six
end Fu

end Directions.BandGap.Lift
