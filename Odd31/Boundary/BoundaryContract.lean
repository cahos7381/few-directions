/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.BoundaryDominant

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

namespace Words

/-! From a non-isometric affine map one can produce a contraction
suited to any digit set. If the scale is near one, take its difference
from one. Otherwise a power gives the required contraction. -/

variable {A : Finset ℝ} {r s m : ℕ} {t q b : ℝ}

def Contracts (A : Finset ℝ) (r : ℕ) (q : ℝ) : Prop :=
  ∀ s t, Near A s (fun x => x+t) → Near A (2*s+2*r) (fun x => x+q*t)

theorem Conjugates.power (hc : Conjugates A r q) (n : ℕ) : Conjugates A (n*r) (q^n) := by
  induction n with
  | zero => intro s t ht; simpa using ht
  | succ n ih =>
    intro s t ht
    rw [pow_succ',mul_assoc]
    exact (hc _ _ (ih _ _ ht)).mono (by rw [Nat.succ_mul n];omega)

theorem Conjugates.difference (hc : Conjugates A r q) : Contracts A r (q-1) := by
  intro s t ht
  have hn : Near A s (fun x => x+ -t) := ht.inv (by intro x; simp) (by intro x; simp)
  have he : (fun x => x+(q-1)*t) =
      (fun x => x+q*t) ∘ (fun x => x+ -t) := by
    funext x; simp only [Function.comp_apply];ring
  rw [he]
  exact ((hc _ _ ht).comp hn).mono (by omega)

theorem both_scales (hq : q≠0) (hp : q≠1) (hm : q≠-1)
    (hg : Near A r (fun x => q*x+b)) :
    ∃ p : ℝ, 1<p ∧ Conjugates A r p ∧ Conjugates A r p⁻¹ := by
  have hi : Near A r (fun x => q⁻¹*x + (-b/q)) := by
    apply hg.inv <;> intro x <;> dsimp only <;> field_simp <;> ring
  have h (t : ℝ) (hc : Conjugates A r t) : Conjugates A r |t| := by
    rcases le_total 0 t with ht|ht
    · rwa [abs_of_nonneg ht]
    rw [abs_of_nonpos ht]
    exact hc.neg
  have h₁ := h q (conjugates hq hg)
  have h₂ := h q⁻¹ (conjugates (inv_ne_zero hq) hi)
  rw [abs_inv] at h₂
  rcases lt_or_gt_of_ne (show |q| ≠ 1 from
    fun he => ((abs_eq (by norm_num : (0:ℝ)≤1)).mp he).elim hp hm) with he|he
  · exact ⟨_,(one_lt_inv₀ (abs_pos.mpr hq)).mpr he,h₂,by rwa [inv_inv]⟩
  exact ⟨_,he,h₁,h₂⟩

theorem contract (hm : 2≤m) (hq : 1<q) (hc : Conjugates A r q) (hi : Conjugates A r q⁻¹) :
    ∃ p : ℝ, 0<p ∧ m*p≤1 ∧ Contracts A (m^2*r) p := by
  by_cases he : (m:ℝ)*(q-1) ≤ 1
  · refine ⟨q-1,sub_pos.mpr hq,he,?_⟩
    intro s t ht
    have hh : r ≤ m^2*r := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    exact (hc.difference s t ht).mono (by omega)
  have hp := zero_lt_one.trans hq
  have ha : (2:ℝ) ≤ q^m := by
    have h := one_add_mul_le_pow (a:=q-1) (by linarith) m
    rw [show 1+(q-1)=q by ring] at h
    linarith
  have hb : (m:ℝ) ≤ q^(m^2) := by
    rw [sq,pow_mul]
    exact (show (m:ℝ) ≤ (2:ℝ)^m by exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le).trans
      (pow_le_pow_left₀ (by norm_num) ha _)
  refine ⟨(q⁻¹)^(m^2),by positivity,?_,?_⟩
  · rw [inv_pow,←div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr hb
  intro s t ht
  exact ((hi.power (m^2)) s t ht).mono (by omega)

end Words

end Boundary

end Directions.Critical
