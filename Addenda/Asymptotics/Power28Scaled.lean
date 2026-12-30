module

public import Addenda.Asymptotics.Power28Uniform
public import Addenda.Asymptotics.Power28Angles

/-!
# All-scale spatial bounds with a class-wide exponent
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open MeasureTheory Filter
open scoped Topology

variable {P W A : Finset ℂ} {ρ r α c : ℝ} {d D J K L : ℕ} {x : ℂ}

def Scaled (P W : Finset ℂ) (K : ℕ) (α : ℝ) : Prop :=
  ∀ x ∈ W, ∀ r : ℝ, 0 ≤ r → ((others P r x).card : ℝ) ≤ 4*K*P.card*r^α

theorem Scaled.mono (h : Scaled P W K α) (hk : K ≤ L) : Scaled P W L α := by
  intro x hx r hr
  apply (h x hx r hr).trans
  gcongr

theorem Scaled.power (h : Scaled P (P \ A) K α) : Sift.Power P A (8*K*2^α) α := by
  intro z r hr
  let T := (P \ A).filter fun p => ‖p-z‖ ≤ r
  rcases lt_or_ge T.card 2 with hk|hk
  · exact le_max_of_le_left (show (T.card:ℝ) ≤ 1 by
      exact_mod_cast (show T.card ≤ 1 by omega))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  have hsub : T.erase x ⊆ others P (2*r) x := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    refine mem_erase.mpr ⟨hne,mem_node.mpr ⟨(mem_sdiff.mp hy).1,?_⟩⟩
    exact (dist_triangle_right _ _ z).trans (by
      rw [dist_eq_norm,dist_eq_norm]
      linarith [(mem_filter.mp hx).2])
  have hcard : T.card ≤ 2*(others P (2*r) x).card := by
    have hh := card_le_card hsub
    rw [card_erase_of_mem hx] at hh
    omega
  have hcard' : (T.card:ℝ) ≤ 2*(others P (2*r) x).card := by exact_mod_cast hcard
  have hh := h x (mem_filter.mp hx).1 (2*r) (by positivity)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr] at hh
  apply le_max_of_le_right
  change (T.card:ℝ) ≤ _
  linarith only [hcard',hh]

theorem wait_pos (L : ℕ) : 0 < waitLevel L := by unfold waitLevel; positivity

theorem slow_count (hp : 0 < ρ) (hu : ρ < 1)
    (hd : 0 < d) (hD : loadCost d 0 ≤ D) {j : ℕ}
    (hr : radius ρ d P.card < r) (hr' : r ≤ (ρ^D)^(j+1)) (hx : x ∈ kept P ρ 1 L) :
    2^j * (others P r x).card ≤ waitLevel L*P.card := by
  rcases le_total (waitLevel L) (2^j) with h|h
  · have hcard := delayed_count hp hu hd hD (hr.trans_le hr') hx h
    apply le_trans _ (hcard.trans (Nat.le_mul_of_pos_left _ (wait_pos L)))
    exact Nat.mul_le_mul (Nat.le_self_pow (by decide : 16 ≠ 0) _)
      (card_le_card (erase_subset_erase x (node_mono P x hr')))
  exact Nat.mul_le_mul h (card_le_card ((erase_subset _ _).trans (filter_subset _ _)))

theorem scaled_pass (hp : 0 < ρ) (hu : ρ < 1)
    (hd : 0 < d) (hD : loadCost d 0 ≤ D)
    (hα : 0 < α) (he : (ρ^D)^α = (2:ℝ)⁻¹) (P : Finset ℂ) (L : ℕ) :
    Scaled P (passed P ρ d L) (waitLevel L) α := by
  intro x hx r hr
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  rcases le_or_gt r (radius ρ d P.card) with h|h
  · rw [empty_others (mem_filter.mp hx).1 hx' h,card_empty,Nat.cast_zero]
    positivity
  have hs : 0 < ρ^D := pow_pos hp _
  have hr' : 0 < r := (pow_pos hp _).trans h
  rcases le_or_gt r (ρ^D) with hs'|hs'
  · have hD' : 0 < D := lt_of_lt_of_le (by unfold loadCost; positivity) hD
    have hl : ρ^D < 1 := pow_lt_one₀ hp.le hu hD'.ne'
    obtain ⟨j,hj,hj'⟩ := gap hs hl hr' hs'
    have hc := slow_count hp hu hd hD h hj' hx
    have hm : (2:ℝ)^j*(others P r x).card ≤ (waitLevel L:ℝ)*P.card := by exact_mod_cast hc
    have hh := (le_inv_mul_iff₀ (by positivity : (0:ℝ) < 2^j)).mpr hm
    exact hh.trans ((mul_le_mul_of_nonneg_right (real_scale hs hα he j hj)
      (by positivity : 0 ≤ (waitLevel L:ℝ)*P.card)).trans_eq (by ring))
  have hc : ((others P r x).card:ℝ) ≤ (waitLevel L:ℝ)*P.card := by
    exact_mod_cast (card_le_card ((erase_subset _ _).trans (filter_subset _ _))).trans
      (Nat.le_mul_of_pos_left _ (wait_pos L))
  have hh := Real.rpow_le_rpow hs.le hs'.le hα.le
  rw [he] at hh
  linarith only [hc,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (waitLevel L:ℝ)*P.card),
    show 0 ≤ (waitLevel L:ℝ)*P.card by positivity]

end Directions.BandGap.Escape28.Power28

