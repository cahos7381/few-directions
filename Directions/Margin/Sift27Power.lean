module

public import Directions.Margin.Sift27Delete

/-!
# Power control for the retained points at all scales
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A T : Finset ℂ} {a : ℕ} {q R r : ℝ} {z : ℂ}

def alpha (a : ℕ) (q : ℝ) : ℝ := (exponent a (q^2))⁻¹
def constant (a : ℕ) (q R : ℝ) : ℝ := 2 * (8 / ((q^2)^a * R)) ^ alpha a q

theorem alpha_pos (ha : 2 ≤ a) (hq : 0 < q) (hu : q < 1) :
    0 < alpha a q := inv_pos.mpr (exponent_pos ha (by positivity) (by nlinarith))

theorem constant_pos (a : ℕ) (hq : 0 < q) (hR : 0 < R) :
    0 < constant a q R := by unfold constant; positivity

theorem cutoff_lt (hd : Deletion P A a q R) (hT : T ⊆ P \ A) (hk : 2 ≤ T.card)
    (hc : ∀ x ∈ T, ‖x-z‖ ≤ r) : cutoff P a q R T < 2 * r := by
  obtain ⟨p,hp,y,hy,hne⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
  have hall (w) (hw : w ∈ T) : ‖w-p‖ ≤ 2 * r := by
    have h := dist_triangle w z p
    rw [dist_comm z p,dist_eq_norm,dist_eq_norm,dist_eq_norm] at h
    linarith [hc w hw,hc p hp]
  by_contra! h
  have hW : Witness P a q R p T :=
    ⟨hT.trans sdiff_subset,hp,hk,fun w hw => (hall w hw).trans h⟩
  exact (hd.apart p (hT hp) y (hT hy) hne T hW).not_ge ((hall y hy).trans h)

theorem size_of_cutoff (hT : T ⊆ P) (hk : 2 ≤ T.card)
    (ha : 2 ≤ a) (hR : 0 < R) (hq : 0 < q) (hu : q < 1)
    (hc : cutoff P a q R T < 2 * r) (hr : 0 ≤ r) :
    (T.card : ℝ) < constant a q R * P.card * r ^ alpha a q := by
  have hk' : (0:ℝ) < T.card := by exact_mod_cast (show 0 < T.card by omega)
  have hkn : (T.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card hT)
  have hn' := hk'.trans_le hkn
  have hq₂ : 0 < q^2 := by positivity
  have hq₂' : q^2 < 1 := by nlinarith
  have hp := exponent_pos ha hq₂ hq₂'
  have hrad := mul_le_mul_of_nonneg_right (radius_factor ha hk' hkn hq₂ hq₂') hR.le
  have ht : 0 < (T.card : ℝ) / (2 * P.card) := by positivity
  have ht' : ((T.card : ℝ) / (2 * P.card))^(exponent a (q^2)) <
      8 / ((q^2)^a * R) * r := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity : 0 < (q^2)^a * R)]
    unfold cutoff at hc
    linarith
  have hfin := Real.rpow_lt_rpow (Real.rpow_nonneg ht.le _) ht' (inv_pos.mpr hp)
  rw [← Real.rpow_mul ht.le,mul_inv_cancel₀ hp.ne',Real.rpow_one,
    Real.mul_rpow (by positivity : 0 ≤ 8 / ((q^2)^a * R)) hr,
    div_lt_iff₀ (by positivity : (0:ℝ) < 2 * P.card)] at hfin
  unfold constant alpha
  exact hfin.trans_eq (by ring)

theorem power_of_deletion (hd : Deletion P A a q R) (ha : 2 ≤ a)
    (hR : 0 < R) (hq : 0 < q) (hu : q < 1) :
    Power P A (constant a q R) (alpha a q) := by
  intro z r hr
  let T := (P \ A).filter fun p => ‖p-z‖ ≤ r
  have hT : T ⊆ P \ A := filter_subset _ _
  by_cases hk : 2 ≤ T.card
  · have hc := cutoff_lt (z := z) (r := r) hd hT hk (fun _ h => (mem_filter.mp h).2)
    exact le_max_of_le_right (size_of_cutoff (hT.trans sdiff_subset) hk ha hR hq hu hc hr).le
  · exact le_max_of_le_left (show (T.card : ℝ) ≤ 1 by
      exact_mod_cast (show T.card ≤ 1 by omega))

end Directions.BandGap.Sift
