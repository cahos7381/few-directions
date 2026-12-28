module

public import Directions.Reduction.MaxVolHankel

/-!
# Restoring the determinant of a weighted Hankel matrix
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

/-- The selected columns are z, the remaining columns y. We need only
single-column optimality, although choosing a global maximum suffices. -/
structure Selected (z d : Fin l → ℂ) (y e : κ → ℂ) : Prop where
  nodes : Function.Injective z
  inside : ∀ i, d i ≠ 0
  outside : ∀ j, e j ≠ 0
  stable : Stable z (amplify d) y (amplify e)

abbrev anchor (z d : Fin l → ℂ) := columns l z (amplify d)
abbrev ratios (z d : Fin l → ℂ) (y e : κ → ℂ) :=
  coordinates z (amplify d) y (amplify e)
abbrev moments (z d : Fin l → ℂ) (y e : κ → ℂ) :=
  hankel l z d + hankel l y e

theorem moment_identity (h : Selected z d y e) :
    moments z d y e = gram (anchor z d) (phases d) +
      gram (anchor z d * ratios z d y e) (phases e) := by
  unfold moments anchor ratios
  rw [factor h.nodes (amp_good h.inside), representation _ _ h.inside, representation _ _ h.outside]

omit [Fintype κ] in
theorem ratio_bound (h : Selected z d y e) : Entries (ratios z d y e) 1 :=
  coordinate_le h.nodes (amp_good h.inside) h.stable

theorem restore (h : Selected z d y e)
    (hA : Entries (anchor z d) a) (ha : 0 ≤ a)
    {s : Finset (Fin l)} {t : Finset κ}
    (hr : ∀ i ∉ s, ∀ j ∉ t, ‖ratios z d y e i j‖ ≤ ε) (he : 0 ≤ ε)
    (h₁ : (l : ℝ) * (Fintype.card κ * ε ^ 2) ≤ 1)
    (h₂ : (l : ℝ) * (l * (Fintype.card κ * ε ^ 2)) ≤ 1 / 3) :
    ∃ Z : Matrix (Fin l) (Fin l) ℂ, Z.rank ≤ 2 * (s.card + t.card) ∧
      Entries Z (((l : ℝ) * a) ^ 2 * (2 * Fintype.card κ)) ∧
      ‖(anchor z d).det‖ ^ 2 / 2 ≤ ‖(moments z d y e + Z).det‖ := by
  rw [moment_identity h]
  simpa only [Fintype.card_fin] using best_lower (unit_phases h.inside)
    (unit_phases h.outside) (ratio_bound h) hA ha hr he
    (by simpa only [Fintype.card_fin]) (by simpa only [Fintype.card_fin])

theorem ceiling (h : Selected z d y e) {Z : Matrix (Fin l) (Fin l) ℂ}
    (hA : Entries (anchor z d)⁻¹ a) (ha : 0 ≤ a)
    (hZ : Entries Z b) (hb : 0 ≤ b) (hk : Z.rank ≤ k) :
    ‖(moments z d y e + Z).det‖ ≤
      ‖(anchor z d).det‖ ^ 2 * (2 ^ l *
        ((1 + (l : ℝ) * ((l * a) ^ 2 * b)) ^ k *
        (1 + (l : ℝ) * Fintype.card κ) ^ l)) := by
  rw [moment_identity h]
  simpa only [Fintype.card_fin] using best_upper (unit_phases h.inside) (unit_phases h.outside)
    (ratio_bound h) (invertible_basis h.nodes (amp_good h.inside)) hA ha hZ hb hk

theorem nonzero_restoration (h : Selected z d y e)
    {s : Finset (Fin l)} {t : Finset κ}
    (hr : ∀ i ∉ s, ∀ j ∉ t, ‖ratios z d y e i j‖ ≤ ε) (he : 0 ≤ ε)
    (h₁ : (l : ℝ) * (Fintype.card κ * ε ^ 2) ≤ 1)
    (h₂ : (l : ℝ) * (l * (Fintype.card κ * ε ^ 2)) ≤ 1 / 3) :
    ∃ Z : Matrix (Fin l) (Fin l) ℂ, Z.rank ≤ 2 * (s.card + t.card) ∧
      (moments z d y e + Z).det ≠ 0 := by
  let a := ∑ i, ∑ j, ‖anchor z d i j‖
  have ha : 0 ≤ a := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  have hA : Entries (anchor z d) a := fun i j =>
    (single_le_sum (f := fun r => ‖anchor z d i r‖) (fun _ _ => norm_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun u => ∑ r, ‖anchor z d u r‖)
        (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ i))
  obtain ⟨Z, hZ, _, hn⟩ := restore h hA ha hr he h₁ h₂
  have hm : 0 < ‖(anchor z d).det‖ :=
    norm_pos_iff.mpr (invertible_basis h.nodes (amp_good h.inside))
  exact ⟨Z, hZ, norm_pos_iff.mp ((by positivity : 0 < ‖(anchor z d).det‖ ^ 2 / 2).trans_le hn)⟩

theorem rank_floor (h : Selected z d y e)
    {s : Finset (Fin l)} {t : Finset κ}
    (hr : ∀ i ∉ s, ∀ j ∉ t, ‖ratios z d y e i j‖ ≤ ε) (he : 0 ≤ ε)
    (h₁ : (l : ℝ) * (Fintype.card κ * ε ^ 2) ≤ 1)
    (h₂ : (l : ℝ) * (l * (Fintype.card κ * ε ^ 2)) ≤ 1 / 3) :
    l ≤ (moments z d y e).rank + 2 * (s.card + t.card) := by
  obtain ⟨Z, hZ, hn⟩ := nonzero_restoration h hr he h₁ h₂
  have hfull := rank_of_det_ne_zero hn
  rw [Fintype.card_fin] at hfull
  exact hfull.symm.le.trans ((rank_plus _ _).trans (Nat.add_le_add_left hZ _))

end MaxVol

end Directions
