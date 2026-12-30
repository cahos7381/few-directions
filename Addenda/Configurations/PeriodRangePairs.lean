module

public import Addenda.Configurations.PeriodRangeBuild

/-!
# Exactly counting the different joint invariants
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PeriodRange

open scoped Classical
open AngleGrid AngleRay AngleSieve AngleFlat Matrix
variable {n m r q d h N J K L : ℕ} {S T : Finset ℕ} {ι κ : Type}
  {a i j k l : ι} {b : κ} {f g y : ι → ℝ} {w : κ → ℝ} {e : ι ≃ κ}
  {c : ℝ} {t : ℤ}
variable {η : ℕ → ι}
variable {X : S ⊕ Fin L → ℝ} {α : ℝ}

/-- Enumeration by free dimension, then by period. -/
def pairs (n : ℕ) : Finset ((_:ℕ) × ℕ) :=
  (range (n+1)).sigma fun q => Icc (if q=0 then n+1 else 1) (2^(n-q))

theorem mem_pairs : ⟨q,d⟩∈pairs n ↔ attained n q d := by
  rw [pairs,mem_sigma,mem_range,mem_Icc,attained_iff]
  dsimp
  split <;> omega

theorem card_pairs (n : ℕ) : (pairs n).card+(n+1)=2^(n+1) := by
  rw [pairs,card_sigma,sum_range_succ']
  have hs : (∑ j∈range n,(Icc (if j+1=0 then n+1 else 1) (2^(n-(j+1)))).card)+1=2^n := by
    have he := sum_range_reflect (fun i => (2:ℕ)^i) n
    have hg := geom_sum_mul_add (1:ℕ) n
    simp only [Nat.card_Icc,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    simp only [show (1:ℕ)+1=2 by rfl,mul_one] at hg
    rw [← hg,← he]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show n-(i+1)=n-1-i by omega]
  rw [Nat.card_Icc,ite_eq_left rfl,Nat.sub_zero,pow_succ]
  have : n<2^n := Nat.lt_two_pow_self
  omega

end PeriodRange

end Directions
