module

public import Directions.Reduction.MaxVolCutoff

/-!
# Phase cancellation, stable weighted Vandermonde columns and a Hankel determinant
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MaxVol Matrix
open scoped Classical Matrix
variable {l N k : ℕ} {κ : Type*} [Fintype κ]
  {z d : Fin l → ℂ} {y e : κ → ℂ} {a b : ℝ}

/-- A constant perturbation compensates for all but inverse-square exchanges. -/
theorem jamison_hankel_lower (hn : 3 ≤ N) (hl : l ≤ N) (hk : Fintype.card κ ≤ N)
    (h : Selected z d y e) (hA : Entries (anchor z d) a) (ha : 0 ≤ a)
    {s : Finset (Fin l)} {t : Finset κ}
    (hr : ∀ i ∉ s, ∀ j ∉ t, ‖ratios z d y e i j‖ ≤ 1 / (N : ℝ) ^ 2) :
    ∃ Z : Matrix (Fin l) (Fin l) ℂ, Z.rank ≤ 2 * (s.card + t.card) ∧
      Entries Z (((l : ℝ) * a) ^ 2 * (2 * Fintype.card κ)) ∧
      ‖(anchor z d).det‖ ^ 2 / 2 ≤ ‖(moments z d y e + Z).det‖ :=
  restore h hA ha hr (by positivity) (scale hn hl hk).1 (scale hn hl hk).2

/-- The cost of a large perturbation grows exponentially only in its rank. -/
theorem jamison_hankel_upper (h : Selected z d y e) {Z : Matrix (Fin l) (Fin l) ℂ}
    (hA : Entries (anchor z d)⁻¹ a) (ha : 0 ≤ a)
    (hZ : Entries Z b) (hb : 0 ≤ b) (hk : Z.rank ≤ k) :
    ‖(moments z d y e + Z).det‖ ≤
      ‖(anchor z d).det‖ ^ 2 * (2 ^ l *
        ((1 + (l : ℝ) * ((l * a) ^ 2 * b)) ^ k *
        (1 + (l : ℝ) * Fintype.card κ) ^ l)) :=
  ceiling h hA ha hZ hb hk

/-- Low Hankel rank forces an exchange with controlled cost outside any small cover. -/
theorem jamison_hankel_exchange (hn : 3 ≤ N) (hl : l ≤ N) (hk : Fintype.card κ ≤ N)
    (h : Selected z d y e) {s : Finset (Fin l)} {t : Finset κ}
    (hr : (moments z d y e).rank + 2 * (s.card + t.card) < l) :
    ∃ i ∉ s, ∃ j ∉ t,
      ‖(anchor z d).det‖ < (N : ℝ) ^ 2 *
        ‖((anchor z d).updateCol i (fun r => columns l y (amplify e) r j)).det‖ :=
  exchange hn hl hk h hr

end Directions
