module

public import Directions.Reduction.BaryFirst

/-!
# Triple contact at every direction whose endpoints are included
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Bary

open scoped Classical
open Wiring Jet Polynomial
variable {P S A T : Finset ℂ} {x y z p q a b : ℂ} {t u d : ℝ}
  {n m k i j r : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

theorem triple (hp : Regular P) (hs : activeSet P t ⊆ S) (j : ℕ) :
    (X-C t)^3 ∣ mix P S j := by
  apply Finset.dvd_sum
  intro x hx
  by_cases ha : x ∈ S
  · rw [factor_zero ha,mul_zero,zero_mul];exact dvd_zero _
  have hw : (Jet.weight P x).eval t = 0 := by
    by_contra h
    exact ha (hs ((active_iff hp).mpr ⟨hx,h⟩))
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hw) _) _

theorem detect (ht : t ∈ D) (he : ∀ u ∈ D, F.eval u = 0)
    (hd : F.natDegree ≤ D.card+1) (hv : (X-C t)^3 ∣ F) : F = 0 := by
  obtain ⟨G,rfl⟩ := hv
  by_cases hg : G = 0
  · rw [hg,mul_zero]
  rw [natDegree_mul (pow_ne_zero 3 (X_sub_C_ne_zero t)) hg,natDegree_pow,natDegree_X_sub_C] at hd
  exfalso
  apply hg
  apply zero_test (D:=D.erase t) (by rw [card_erase_of_mem ht];omega)
  intro u hu
  obtain ⟨hne,hu⟩ := mem_erase.mp hu
  have hx := he _ hu
  rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hx
  exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hne))

theorem contact (hp : Regular P) (hr : Index P r) (ht : t ∈ slopeSet P)
    (hs : activeSet P t ⊆ S) (hk : j+S.card ≤ r+1) :
    mix P S j = 0 := by
  unfold Index at hr
  apply detect ht (fun _ h => on_nodes hp h S j) _ (triple hp hs j)
  exact (bound hp S j).trans (by omega)

end Bary

end Directions
