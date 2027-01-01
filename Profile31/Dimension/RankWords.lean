/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.RankLines

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace MixedRank
open Fibres Real
variable {A B : Finset ℂ} {H : AddSubgroup ℂ} {r e : ℕ}
variable {ι : Type*} {v : ι → ℂ} {x t u : ℂ}

variable {K : IntermediateField ℚ ℂ} {a : ℝ}

theorem digit_field (hu : u ∈ K) (hx : x ∈ digits 2 u n) : x ∈ K := by
  induction n generalizing x with
  | zero => rw [digits, mem_singleton] at hx; rw [hx]; exact K.zero_mem
  | succ n ih =>
    obtain ⟨y,hy,h⟩ := mem_two.mp hx
    rcases h with rfl | rfl
    · exact K.mul_mem hu (ih hy)
    · exact K.add_mem K.one_mem (K.mul_mem hu (ih hy))

/-- Cost of one step encoding both the digit alphabet and the outer monomial. -/
def length (d m : ℕ) := 2 * (4 + 2*m + 2*d)

theorem finite (ha : A.Nonempty) (hs : Step A (4*e) t) (ht : t ≠ 0)
    (hv : AlgebraicIndependent K q) (hq : ∀ i, Action A e (q i))
    (hu : u ∈ K) (hg : Action A (m*e) u)
    (hn : length d m * n * e ≤ A.card) :
    ((n:ℝ)+1)^d * log (digits 2 u n).card ≤ 2 * log A.card := by
  let w := fun i : Fin d → Fin (n+1) => Dimension.word q i * t
  have hw : LinearIndependent K w := (word_independent hv n).map' (LinearMap.mulRight K t)
    (LinearMap.ker_eq_bot.mpr (by intro x y h; exact mul_right_cancel₀ ht h))
  let r := n*(4*e+2*(m*e))+2*(d*n*e)
  have hk : 2*r ≤ A.card := by
    rw [show 2*r = length d m * n * e by unfold r length; ring]
    exact hn
  have hm : ∀ i, ∀ x ∈ digits 2 u n, Step A r (x*w i) := by
    intro i x hx
    have h := (Dimension.word_action hq i).scale (binary_step hg hs hx)
    rw [show x*w i = Dimension.word q i * (x*t) by unfold w; ring]
    exact h
  simpa [Fintype.card_fun] using product ha hk (digit_zero (by decide : 2≤2) u n)
    (fun _ hx => digit_field hu hx) hw hm univ

theorem raw (ha : A.Nonempty) (hs : Step A (4*e) t) (ht : t ≠ 0)
    (hv : AlgebraicIndependent K q) (hq : ∀ i, Action A e (q i))
    (hu : u ∈ K) (hg : Action A (m*e) u)
    (ha₀ : 1 < a) (ha₁ : ∀ n : ℕ, a^n ≤ ((digits 2 u n).card:ℝ))
    (hn : length d m * n * e ≤ A.card) :
    (n:ℝ)^(d+1) * log a ≤ 2 * log A.card := by
  have hh := log_le_log (pow_pos (zero_lt_one.trans ha₀) n) (ha₁ n)
  rw [log_pow] at hh
  rw [pow_succ, mul_assoc]
  have hla := log_pos ha₀
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) d)
    hh (by positivity) (by positivity)).trans (finite ha hs ht hv hq hu hg hn)

end MixedRank

end ComplexGap


end Directions.Critical
