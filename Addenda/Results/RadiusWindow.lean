module

public import Addenda.Results.RadiusMass

/-!
# Separating a short interval of powers of a long root
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Radius

open Conductor Directions.Torsion
open scoped Classical

variable {x y z u v w a b c p q r s : ℂ} {n h l k : ℕ} {j : ℚ}

local notation "W" => Conductor.weight

structure Long (b : ℂ) : Prop where
  unit : ‖b‖ = 1
  large : ∀ n : ℕ, 0 < n → n ≤ 6 → b^n ≠ 1

variable {d e i : ℤ}

theorem real_root (ho : Odd h) (hx : x^h = 1) (he : conj x = x) : x = 1 := by
  have hp : 0 < h := by obtain ⟨l,hl⟩ := ho;omega
  have hv := unit_conj (pow_unit hp hx)
  rw [he,←pow_two] at hv
  have ht : x^1 = 1 := Conductor.lower hx (Nat.coprime_two_left.mpr ho) (h := 1) (by simpa using hv)
  simpa using ht

theorem Long.real (l : Long b) : conj b ≠ b :=
  fun e => l.large 2 (by decide) (by decide) (even_pow l.unit e (dvd_refl _))

theorem Long.flip (l : Long b) (d : ℤ) : conj (b^d) = b^(-d) := by
  have he : conj b = b⁻¹ :=
    (mul_right_inj' (unit_ne l.unit)).mp ((unit_conj l.unit).trans (mul_inv_cancel₀ (unit_ne l.unit)).symm)
  rw [map_zpow₀,he,inv_zpow,zpow_neg]

theorem Long.strict (l : Long b) (h₁ : -3 ≤ d) (h₂ : e ≤ 3) (hlt : d < e) :
    b^e ≠ b^d := by
  intro he
  apply l.large (e-d).toNat (by omega) (by omega)
  rw [←zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_sub₀ (unit_ne l.unit),he,
    div_self (zpow_ne_zero _ (unit_ne l.unit))]

theorem Long.matching (l : Long b) (h₁ : -3 ≤ d) (h₂ : d ≤ 3) (h₃ : -3 ≤ e) (h₄ : e ≤ 3) :
    b^d = b^e ↔ d = e := by
  refine ⟨fun he => ?_,fun h => by rw [h]⟩
  rcases lt_trichotomy d e with ht|ht|ht
  · exact (l.strict h₁ h₄ ht he.symm).elim
  · exact ht
  exact (l.strict h₃ h₂ ht he).elim

def tick (i d : ℤ) (u : ℂ) :=
  (if d = i then u else 0) - (if -d = i then conj u else 0)

theorem Long.tick_eq (l : Long b) (hd : -3 ≤ d) (hd' : d ≤ 3)
    (hi : -3 ≤ i) (hi' : i ≤ 3) (u : ℂ) :
    W (b^i) (b^d) u = tick i d u := by
  simp only [Conductor.weight,tick,l.flip,l.matching hd hd' hi hi',
    l.matching (show -3 ≤ -d by omega) (show -d ≤ 3 by omega) hi hi']

theorem Long.recover (l : Long b) (hd : -1 ≤ d) (hd' : d ≤ 1)
    (hh : W b (c*b^d) u ≠ 0) :
    ∃ e : ℤ, -2 ≤ e ∧ e ≤ 2 ∧ c = b^e := by
  have ht : c*b^d = b ∨ c*b^d = conj b := by
    by_contra! he
    have hn : conj (c*b^d) ≠ b := fun h =>
      he.2 ((starRingEnd_self_apply (c*b^d)).symm.trans (congrArg (conj) h))
    exact hh (by rw [Conductor.weight,ite_eq_right he.1,ite_eq_right hn,sub_zero])
  have hn := unit_ne l.unit
  rcases ht with ht|ht
  · refine ⟨1-d,by omega,by omega,?_⟩
    rw [zpow_sub₀ hn,zpow_one,eq_div_iff (zpow_ne_zero _ hn),ht]
  refine ⟨-1-d,by omega,by omega,?_⟩
  rw [zpow_sub₀ hn,eq_div_iff (zpow_ne_zero _ hn),ht,←l.flip,zpow_one]

end Radius

end Directions
