/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.RankWords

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

variable {a : ℝ} {L : ℕ}

def constant (d L : ℕ) (a : ℝ) : ℝ := a / ((2*L:ℝ)^(d+1)*(a+2))

theorem constant_pos (d : ℕ) (hL : 0 < L) (ha : 0 < a) : 0 < constant d L a := by
  unfold constant
  positivity

theorem inverse (d : ℕ) (hk : 2 ≤ k) (he : 0 < e) (hL : 0 < L) (ha : 0 < a)
    (h : ∀ n : ℕ, L*n*e ≤ k → (n:ℝ)^(d+1)*a ≤ 2 * log k) :
    constant d L a * (k:ℝ)^(d+1) ≤ (e:ℝ)^(d+1)*(1+log (1+k:ℝ)) := by
  let n := ⌊(k:ℝ)/(L*e)⌋₊
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn : (n:ℝ) ≤ (k:ℝ)/(L*e) := Nat.floor_le (by positivity)
  have he' : L*n*e ≤ k := by
    have hy := (le_div_iff₀ (by positivity)).mp hn
    exact_mod_cast (show (L:ℝ)*n*e ≤ k by linarith only [hy])
  have hu : (k:ℝ) ≤ (n+1:ℝ)*(L*e) := (div_le_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _).le
  have hl : log k ≤ log (1+k:ℝ) := log_le_log hk' (by linarith)
  have hw : 0 ≤ log (1+k:ℝ) := log_nonneg (by linarith)
  let j := max 1 n
  have hx : (k:ℝ) ≤ 2*L*e*j := by
    have h₁ : 1 ≤ (j:ℝ) := by exact_mod_cast (le_max_left 1 n)
    have h₂ : (n:ℝ) ≤ j := by exact_mod_cast (le_max_right 1 n)
    have h₃ : (n+1:ℝ) ≤ 2*j := by linarith
    exact hu.trans ((mul_le_mul_of_nonneg_right h₃ (by positivity)).trans_eq (by ring))
  have hh : (j:ℝ)^(d+1)*a ≤ (a+2)*(1+log (1+k:ℝ)) := by
    rcases le_total 1 n with h₁ | h₁
    · rw [show j=n from max_eq_right h₁]
      exact (h n he').trans (by nlinarith)
    rw [show j=1 from max_eq_left h₁, Nat.cast_one, one_pow, one_mul]
    nlinarith
  unfold constant
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ a * (2*L*e*j:ℝ)^(d+1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hk'.le hx _) ha.le
    _ = (2*L*e:ℝ)^(d+1) * ((j:ℝ)^(d+1)*a) := by rw [mul_pow]; ring
    _ ≤ (2*L*e:ℝ)^(d+1) * ((a+2)*(1+log (1+k:ℝ))) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by rw [mul_pow (2*L:ℝ) (e:ℝ)]; ring

/-- One nontorsion multiplier and d algebraically independent multipliers over its field. -/
theorem affine {K : IntermediateField ℚ ℂ} (hv : AlgebraicIndependent K q)
    (hu : u ∈ K) (hu₀ : u ≠ 0) (hu₁ : Infinite u) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {A : Finset ℂ} {e : ℕ} {t : ℂ}, 2 ≤ A.card →
      Step A (4*e) t → t ≠ 0 → (∀ i, Action A e (q i)) → Action A (m*e) u →
      c * (A.card:ℝ)^(d+1) ≤ (e:ℝ)^(d+1)*(1+log (1+A.card:ℝ)) := by
  obtain ⟨a,ha,hg⟩ := fixed_growth hu₀ hu₁
  have hL : 0 < length d m := by unfold length; omega
  refine ⟨_,constant_pos d hL (log_pos ha),?_⟩
  intro A e t hk hs ht hq hf
  have hA : A.Nonempty := card_pos.mp (by omega)
  have he := Dimension.step_pos hA ht hs
  exact inverse d hk (by omega) hL (log_pos ha) (fun _ hn =>
    raw hA hs ht hv hq hu hf ha hg hn)

end MixedRank

end ComplexGap


end Directions.Critical
