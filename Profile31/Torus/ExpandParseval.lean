/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Torus.ExpandGrid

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

private def transform (b : Axis d n) (ζ : ℂ) (f : Axis d n → ℂ) :=
  ∑ i, f i * mon (node ζ b) i

private theorem transform_sum (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (f : Axis d n → ℂ) :
    (∑ b : Axis d n, transform b ζ f * conj (transform b ζ f)) =
    (n:ℂ)^d * ∑ i, f i * conj (f i) := by
  simp only [transform, map_sum, map_mul]
  calc
    _ = ∑ b : Axis d n, ∑ i, ∑ j, f i * conj (f j) *
        (mon (node ζ b) i * conj (mon (node ζ b) j)) := by
      refine sum_congr rfl (fun b _ => ?_)
      rw [sum_mul]
      refine sum_congr rfl (fun i _ => ?_)
      rw [mul_sum]
      exact sum_congr rfl (fun j _ => by ring)
    _ = ∑ i, ∑ j, f i * conj (f j) *
        (∑ b : Axis d n, mon (node ζ b) i * conj (mon (node ζ b) j)) := by
      rw [sum_comm]
      refine sum_congr rfl (fun i _ => ?_)
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      simp_rw [orthogonal hn hζ]
      rw [mul_sum]
      refine sum_congr rfl (fun i _ => ?_)
      simp [mul_ite, mul_comm]

def hamming [Fintype ι] {α : Type*} [DecidableEq α] (f g : ι → α) :=
  (univ.filter fun i => f i ≠ g i).card

theorem mean_square (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (f g : Axis d n → Bool) :
    (∑ b : Axis d n, ‖layer (node ζ b) f - layer (node ζ b) g‖^2) =
      (n:ℝ)^d * hamming f g := by
  let F := fun i => bit (f i)-bit (g i)
  have he (b : Axis d n) : layer (node ζ b) f - layer (node ζ b) g = transform b ζ F := by
    simp only [transform, F, layer, sub_mul, sum_sub_distrib]
  have hz : (∑ i, F i * conj (F i)) = (hamming f g:ℂ) := by
    rw [hamming,card_filter]
    push_cast
    refine sum_congr rfl (fun i _ => ?_)
    unfold F
    cases f i <;> cases g i <;> simp [bit]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_natCast]
  simp_rw [he, ←Complex.normSq_eq_norm_sq, ←Complex.mul_conj]
  rw [transform_sum hn hζ, hz]

end Expand

end ComplexGap


end Directions.Critical
