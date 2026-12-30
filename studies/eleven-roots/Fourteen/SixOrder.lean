/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.IntegerBounds

/-!
# Roots of unity in an odd cyclotomic field
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Fourteen
namespace Six
open _root_.Fourteen.Torsion IntermediateField
open scoped ComplexConjugate

variable {m n i j : ℕ} {a : ℂ}

theorem joint (hm : 0<m) (hn : 0<n) (hc : m.Coprime n)
    (hi : i.Coprime m) (hj : j.Coprime n) :
    ∃ σ : ℂ ≃+* ℂ, (∀ z : ℂ, z^m=1 → σ z=z^i) ∧ (∀ z : ℂ, z^n=1 → σ z=z^j) := by
  obtain ⟨e,h₁,h₂⟩ := Nat.chineseRemainder hc i j
  have ha : e.Coprime m := h₁.gcd_eq.trans hi
  have hb : e.Coprime n := h₂.gcd_eq.trans hj
  obtain ⟨σ,hσ⟩ := powers (mul_pos hm hn) (ha.mul_right hb)
  refine ⟨σ,fun z hz => ?_,fun z hz => ?_⟩
  · exact (hσ z (by rw [pow_mul,hz,one_pow])).trans (pow_eq_pow_of_modEq h₁ hz)
  exact (hσ z (by rw [mul_comm,pow_mul,hz,one_pow])).trans (pow_eq_pow_of_modEq h₂ hz)

theorem can_move (hm : 0<m) (ha : a∈cyc m) (hn : 0<n) (he : IsPrimitiveRoot a n) :
    (1+2*m).Coprime n := by
  by_contra hc
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hcp : p.Coprime (2*m) :=
    Nat.Coprime.of_dvd_left h₁ (Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _))
  have hz : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn h₂) hp.pos
  have ha' : IsPrimitiveRoot (a^(n/p)) p := by
    have hh := he.pow_of_dvd hz.ne' (Nat.div_dvd_of_dvd h₂)
    have hr : n/(n/p)=p := by
      calc
        n/(n/p) = ((n/p)*p)/(n/p) := congrArg (·/(n/p)) (Nat.div_mul_cancel h₂).symm
        _ = p := Nat.mul_div_cancel_left _ hz
    rwa [hr] at hh
  obtain ⟨σ,hσ,hσ'⟩ := joint hp.pos hm
    (Nat.Coprime.of_dvd_right (dvd_mul_left m 2) hcp)
    (Nat.Coprime.of_dvd_left (dvd_mul_right 2 m) hcp.symm) (Nat.coprime_one_left _)
  have hx : a^(n/p)∈cyc m := by simpa only [zpow_natCast] using (cyc m).pow_mem ha (n/p : ℕ)
  have hf := fixed hx σ
    (by rw [hσ' _ (Apex.edge_root hm).pow_eq_one,pow_one])
  rw [hσ _ ha'.pow_eq_one,sq] at hf
  exact ha'.ne_one hp.one_lt (mul_left_cancel₀ (ha'.ne_zero hp.ne_zero) (hf.trans (mul_one _).symm))

theorem torsion_order (hm : 0<m) (ha : a∈cyc m) (hn : 0<n) (he : a^n=1) :
    a^(2*m)=1 := by
  have ho := orderOf_dvd_of_pow_eq_one he
  have hp := Nat.pos_of_dvd_of_pos ho hn
  have hc := can_move hm ha hp (IsPrimitiveRoot.orderOf _)
  obtain ⟨σ,hσ⟩ := powers (mul_pos hp hm) (hc.mul_right
    (Nat.Coprime.of_dvd_right (dvd_mul_left m 2)
      (Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _))))
  have hf := fixed ha σ (by
    rw [hσ _ (by rw [mul_comm,pow_mul,(Apex.edge_root hm).pow_eq_one,one_pow]),pow_add,pow_one,
      show (Apex.edge m)^(2*m) = 1 by rw [mul_comm,pow_mul,(Apex.edge_root hm).pow_eq_one,one_pow],
      mul_one])
  rw [hσ _ (by rw [pow_mul,pow_orderOf_eq_one,one_pow]),pow_add,pow_one] at hf
  exact mul_left_cancel₀ (unit_ne (root_unit hn he)) (hf.trans (mul_one _).symm)

theorem unit_order (hm : 0<m) (ha : a∈cyc m) (hi : IsIntegral ℤ a) (hr : ‖a‖=1) :
    a^(2*m)=1 := by
  have hu (σ : ℂ ≃+* ℂ) : ‖σ a‖ ≤ 1 := by
    have hx : σ a * conj (σ a) = 1 := by
      rw [← map_conj hm ha, ← map_mul, unit_conj hr, map_one]
    have he := congrArg norm hx
    rw [norm_mul,norm_conj,norm_one] at he
    nlinarith [norm_nonneg (σ a)]
  obtain ⟨n,hn,he⟩ := integer_torsion hi (unit_ne hr) hu
  exact torsion_order hm ha hn he

end Six
end Fourteen
