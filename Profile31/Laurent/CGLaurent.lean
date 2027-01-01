/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.CGMain
public import Profile31.Algebraic.CGAlgCut

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

/-- A Laurent monomial in the prescribed generators times a root of unity. -/
def Laurent (q : Fin d → ℂ) (v : ℂ) : Prop :=
  ∃ (ξ : ℂ) (e : Fin d → ℤ), (∃ m : ℕ, 0<m ∧ ξ^m=1) ∧ v=ξ*∏ i, q i^e i

namespace PowerBox

variable {u v : ℂ} {r s : ℕ}

theorem mul (hu : Near U r (u*·)) (hv : Near U s (v*·)) :
    Near U (r+s) ((u*v)*·) := by
  rw [show ((u*v)*·)=(u*·) ∘ (v*·) from funext fun x => mul_assoc u v x]
  exact hu.comp hv

theorem one (U : Finset ℂ) : Near U 0 ((1:ℂ)*·) := by
  simp only [one_mul]
  exact Near.refl U

theorem power (hu : Near U r (u*·)) (m : ℕ) : Near U (m*r) (u^m*·) := by
  induction m with
  | zero => rw [pow_zero,zero_mul];exact one _
  | succ m ih => rw [pow_succ,Nat.succ_mul];exact mul ih hu

theorem integer (h : u≠0) (hu : Near U r (u*·)) (m : ℤ) :
    Near U (m.natAbs*r) (u^m*·) := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast,Int.natAbs_natCast,zpow_natCast];exact power hu _
  | negSucc n =>
    rw [Int.natAbs_negSucc,zpow_negSucc,←inv_pow]
    exact power (hu.inv (inv_mul_cancel_left₀ h) (mul_inv_cancel_left₀ h)) _

theorem monomial (hq : ∀ i, q i≠0) (h : ∀ i, Near U r (q i*·))
    (e : Fin d → ℤ) (I : Finset (Fin d)) :
    Near U ((∑ i∈I, (e i).natAbs)*r) ((∏ i∈I, q i^e i)*·) := by
  induction I using Finset.induction_on with
  | empty => rw [sum_empty,zero_mul,prod_empty];exact one _
  | @insert i I hi ih =>
    rw [sum_insert hi,prod_insert hi,add_mul]
    exact mul (integer (hq i) (h i) (e i)) ih

theorem rotation (h : ∀ a∈U, u*a∈U) (hu : u≠0) : Near U 0 (u*·) := by
  refine ⟨mul_right_injective₀ hu,?_⟩
  have hs : U.image (u*·) ⊆ U := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact h y hy
  rw [sdiff_eq_empty_iff_subset.mpr hs,card_empty]

theorem laurent_step (hq : ∀ i, q i≠0) (h : ∀ i, Near U r (q i*·))
    (h₀ : ∀ a∈U, u*a∈U) (hu : u≠0) (e : Fin d → ℤ)
    (he : (∑ i, (e i).natAbs) ≤ m) :
    Near U (m*r) ((u*∏ i, q i^e i)*·) := by
  have hh := mul (rotation h₀ hu) (monomial hq h e univ)
  rw [zero_add] at hh
  exact hh.mono (Nat.mul_le_mul_right _ he)

end PowerBox

end ComplexGap


end Directions.Critical
