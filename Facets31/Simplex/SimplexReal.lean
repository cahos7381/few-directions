/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Simplex.SimplexBound

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Simplex
open Real
open scoped Pointwise
variable {d k n m : ℕ} {x y z h : ℝ}

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {A E : Finset V} {v : Fin d → V}

theorem Covers.threshold (h : Covers A E v) (hd : 0 < d) (hv : LinearIndependent ℚ v)
    (ha : (n+d).choose d ≤ A.card) : (n+d).choose (d-1) ≤ E.card := by
  have ha' : rise d (n+1) ≤ (A.card:ℝ) := by
    rw [rise_nat]
    exact_mod_cast ha
  have hh := h.binomial hd hv (by simp) ha'
  cases d with
  | zero => omega
  | succ d =>
    rw [rise_diff, ← Nat.cast_succ, rise_nat] at hh
    rw [Nat.succ_sub_one, Nat.add_succ, ← Nat.succ_add]
    exact_mod_cast hh

theorem Covers.real_bound (h : Covers A E v) (hd : 0 < d) (hv : LinearIndependent ℚ v)
    (ha : A.Nonempty) :
    d / (d.factorial:ℝ)^((d:ℝ)⁻¹) * (A.card:ℝ)^(1-(d:ℝ)⁻¹) ≤ (E.card:ℝ) := by
  have hpow : (d:ℝ)^d * (A.card:ℝ)^(d-1) ≤ d.factorial * (E.card:ℝ)^d := by
    exact_mod_cast h.power hd hv ha
  have hh := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ (d:ℝ)⁻¹)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.pow_rpow_inv_natCast (by positivity) hd.ne',
    Real.pow_rpow_inv_natCast (by positivity) hd.ne',
    ← Real.rpow_natCast_mul (by positivity), Nat.cast_sub hd, Nat.cast_one] at hh
  have hd' : (d:ℝ) ≠ 0 := by positivity
  rw [sub_mul, mul_inv_cancel₀ hd', one_mul] at hh
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm (E.card:ℝ)])

section Sumset
variable [DecidableEq V]

omit [Module ℚ V] in
theorem external (A : Finset V) (v : Fin d → V) :
    Covers A ((A + insert 0 (univ.image v)) \ A) v ∧
    ((A + insert 0 (univ.image v)) \ A).card = (A + insert 0 (univ.image v)).card - A.card := by
  let D := insert 0 (univ.image v)
  have hs : A ⊆ A+D := by
    intro a ha
    exact mem_add.mpr ⟨a, ha, 0, mem_insert_self _ _, add_zero _⟩
  refine ⟨?_, card_sdiff_of_subset hs⟩
  intro a ha i
  exact or_iff_not_imp_left.mpr (fun hy => mem_sdiff.mpr ⟨add_mem_add ha
    (mem_insert_of_mem (mem_image_of_mem v (mem_univ i))), hy⟩)

theorem threshold (hd : 0 < d) (hv : LinearIndependent ℚ v)
    (ha : (n+d).choose d ≤ A.card) :
    (n+d).choose (d-1) ≤ (A + insert 0 (univ.image v)).card - A.card := by
  rw [← (external A v).2]
  exact (external A v).1.threshold hd hv ha

theorem real_bound (hd : 0 < d) (hv : LinearIndependent ℚ v) (ha : A.Nonempty) :
    d / (d.factorial:ℝ)^((d:ℝ)⁻¹) * (A.card:ℝ)^(1-(d:ℝ)⁻¹) ≤
      (((A + insert 0 (univ.image v)).card - A.card : ℕ):ℝ) := by
  rw [← (external A v).2]
  exact (external A v).1.real_bound hd hv ha

end Sumset

end Simplex

end ComplexGap


end Directions.Critical
