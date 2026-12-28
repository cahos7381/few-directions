module

public import Directions.Reduction.MaxVolRestoration

/-!
# An explicit inverse-square cutoff for admissible exchanges
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace MaxVol

open Matrix
open scoped Classical Matrix
variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype τ]
variable {A B C T : Matrix ι ι ℂ} {k : ℕ} {a b ε : ℝ}

open Polynomial
variable {l : ℕ} {z d : Fin l → ℂ} {y e : κ → ℂ}

theorem inverse_square {x y n : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hn : 3 ≤ n) (h₁ : x ≤ n) (h₂ : y ≤ n) :
    x * (y * (1 / n ^ 2) ^ 2) ≤ 1 ∧
    x * (x * (y * (1 / n ^ 2) ^ 2)) ≤ 1 / 3 := by
  have hp : 0 < n := by linarith
  have ht : n * (n * (1 / n ^ 2) ^ 2) = 1 / n ^ 2 := by field_simp
  constructor
  · calc
      _ ≤ n * (n * (1 / n ^ 2) ^ 2) := by gcongr
      _ = _ := ht
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  · calc
      _ ≤ n * (n * (n * (1 / n ^ 2) ^ 2)) := by gcongr
      _ = 1 / n := by rw [ht]; field_simp
      _ ≤ 1 / 3 := by gcongr

theorem scale {N : ℕ} (hn : 3 ≤ N) (hl : l ≤ N) (hk : Fintype.card κ ≤ N) :
    (l : ℝ) * (Fintype.card κ * (1 / (N : ℝ) ^ 2) ^ 2) ≤ 1 ∧
    (l : ℝ) * (l * (Fintype.card κ * (1 / (N : ℝ) ^ 2) ^ 2)) ≤ 1 / 3 :=
  inverse_square (by positivity) (by positivity) (by exact_mod_cast hn)
    (by exact_mod_cast hl) (by exact_mod_cast hk)

theorem exchange {N : ℕ} (hn : 3 ≤ N) (hl : l ≤ N) (hk : Fintype.card κ ≤ N)
    (h : Selected z d y e) {s : Finset (Fin l)} {t : Finset κ}
    (hr : (moments z d y e).rank + 2 * (s.card + t.card) < l) :
    ∃ i ∉ s, ∃ j ∉ t,
      ‖(anchor z d).det‖ < (N : ℝ) ^ 2 *
        ‖((anchor z d).updateCol i (fun r => columns l y (amplify e) r j)).det‖ := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm : 0 < ‖(anchor z d).det‖ :=
    norm_pos_iff.mpr (invertible_basis h.nodes (amp_good h.inside))
  by_contra! hh
  obtain ⟨h₁,h₂⟩ := scale hn hl hk
  refine hr.not_ge (rank_floor h (s := s) (t := t) ?_ (by positivity) h₁ h₂)
  intro i hi j hj
  have hu := hh i hi j hj
  unfold anchor at hu hm
  rw [replace_column h.nodes (amp_good h.inside), norm_mul, ← mul_assoc] at hu
  have he := (mul_le_mul_iff_left₀ hm).mp (hu.trans_eq (one_mul _).symm)
  exact (le_div_iff₀' (by positivity)).mpr he

end MaxVol

end Directions
