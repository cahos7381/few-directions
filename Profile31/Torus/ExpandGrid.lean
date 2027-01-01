/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Torus.ExpandInput

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Expand
open Real
variable {A B : Finset ℂ} {H : AddSubgroup ℂ} {r e : ℕ}
variable {ι : Type*} {v : ι → ℂ} {x t u : ℂ}

open scoped ComplexConjugate

variable {ζ : ℂ}

/-- The finite torus grid used to separate coefficients without any integration. -/
def node (ζ : ℂ) (b : Axis d n) (i : Fin d) := ζ ^ (b i:ℕ)

theorem node_norm (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (b : Axis d n) (i : Fin d) :
    ‖node ζ b i‖ = 1 := by
  rw [node, norm_pow, hζ.norm'_eq_one hn.ne', one_pow]

private theorem unit (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (i : Fin n) :
    ζ ^ (i:ℕ) * conj (ζ ^ (i:ℕ)) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hζ.norm'_eq_one hn.ne']
  simp

private theorem geo (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (i j : Fin n) :
    (∑ a : Fin n, (ζ^(i:ℕ)*conj (ζ^(j:ℕ)))^(a:ℕ)) =
      if i = j then (n:ℂ) else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [unit hn hζ, one_pow]
    simp
  rw [ite_eq_right hij]
  let z := ζ^(i:ℕ)*conj (ζ^(j:ℕ))
  have hz : z ≠ 1 := by
    intro h
    apply hij
    apply Fin.ext
    apply hζ.pow_inj i.isLt j.isLt
    calc
      _ = ζ^(i:ℕ) * (ζ^(j:ℕ) * conj (ζ^(j:ℕ))) := by rw [unit hn hζ,mul_one]
      _ = z * ζ^(j:ℕ) := by unfold z; ring
      _ = _ := by rw [h,one_mul]
  have hp : z^n = 1 := by
    unfold z
    rw [mul_pow, ←map_pow, ←pow_mul, ←pow_mul,
      Nat.mul_comm i.val n, Nat.mul_comm j.val n, pow_mul, pow_mul, hζ.pow_eq_one]
    simp
  rw [Fin.sum_univ_eq_sum_range (fun i => z^i)]
  exact (mul_eq_zero.mp ((geom_sum_mul z n).trans (sub_eq_zero.mpr hp))).resolve_right
    (sub_ne_zero.mpr hz)

theorem orthogonal (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (a c : Axis d n) :
    (∑ b : Axis d n, mon (node ζ b) a * conj (mon (node ζ b) c)) =
      if a = c then (n:ℂ)^d else 0 := by
  let f := fun (i : Fin d) (j : Fin n) =>
    (ζ^(a i:ℕ)*conj (ζ^(c i:ℕ)))^(j:ℕ)
  calc
    _ = ∑ b : Axis d n, ∏ i, f i (b i) := by
      refine sum_congr rfl (fun b _ => ?_)
      rw [mon,mon,map_prod,←prod_mul_distrib]
      refine prod_congr rfl (fun i _ => ?_)
      unfold f node
      rw [mul_pow, ←map_pow, ←pow_mul, ←pow_mul, ←pow_mul, ←pow_mul]
      rw [Nat.mul_comm (b i).val (a i).val, Nat.mul_comm (b i).val (c i).val]
    _ = ∏ i, ∑ j, f i j := (Fintype.prod_sum f).symm
    _ = ∏ i, if a i = c i then (n:ℂ) else 0 :=
      prod_congr rfl (fun i _ => geo hn hζ (a i) (c i))
    _ = _ := by rw [Fintype.prod_ite_zero]; simp [funext_iff]

end Expand

end ComplexGap


end Directions.Critical
