module

public import Addenda.Asymptotics.Power28Balls

/-!
# Power bounds after removal of a vanishing fraction
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open MeasureTheory Filter
open scoped Topology

variable {P W A : Finset ℂ} {α : ℝ}

theorem Clean.power (h : Clean P (P \ A) α) : Sift.Power P A (8*2^α) α := by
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

theorem removals (P W A : Finset ℂ) :
    (P \ (W \ A)).card ≤ (P \ W).card + A.card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  by_cases ha : x ∈ A
  · exact mem_union_right _ ha
  exact mem_union_left _ (mem_sdiff.mpr ⟨hx,fun hw => hn (mem_sdiff.mpr ⟨hw,ha⟩)⟩)

end Directions.BandGap.Escape28.Power28

namespace Directions.BandGap.Escape28

open MeasureTheory Filter Power28
open scoped Topology

variable {P : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {B c : ℝ}

/-- Remove a vanishing fraction of centers. Counts at the remaining centers
include all other original points. The second bound is for arbitrary disks. -/
theorem Limit.power_trim (h : Limit P μ Λ B c) (hc : c < 2) :
    ∃ α : ℝ, 0 < α ∧ ∃ A : ℕ → Finset ℂ,
      (∀ i, A i ⊆ P i ∧ Clean (P i) (P i \ A i) α ∧
        Sift.Power (P i) (A i) (8*2^α) α) ∧
      ∀ k : ℕ, 0 < k → ∀ᶠ i in atTop, k*(A i).card ≤ (P i).card := by
  obtain ⟨C,hC,J,htrim⟩ := h.trim hc (show 0 < 1 by decide)
  let ρ := Real.exp (-(C:ℝ))
  have hp : 0 < ρ := Real.exp_pos _
  have hρ : ρ < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < (C:ℝ) := by exact_mod_cast hC
    linarith)
  obtain ⟨A,hA,hcut⟩ := limit_radius h hc hp hρ htrim
  let D := loadCost A J
  have hD : 0 < D := by unfold D loadCost; positivity
  obtain ⟨α,hα,he⟩ := half_exp (pow_pos hp D) (pow_lt_one₀ hp.le hρ hD.ne')
  let F := fun i => kept (P i) ρ 1 J \ closeSet (P i) (Power28.radius ρ A (P i).card)
  let E := fun i => P i \ F i
  refine ⟨α,hα,E,?_,?_⟩
  · intro i
    have hF : Clean (P i) (F i) α := retained hp hρ hA le_rfl hα he (P i) 1
    have hsub : P i \ E i ⊆ F i := by
      intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      exact of_not_not fun hf => hn (mem_sdiff.mpr ⟨hx,hf⟩)
    have hg : Clean (P i) (P i \ E i) α := fun x hx => hF x (hsub hx)
    exact ⟨sdiff_subset,hg,hg.power⟩
  intro k hk
  filter_upwards [htrim (2*k) (by positivity),hcut (2*k) (by positivity)] with i hi he'
  unfold E F
  linarith only [hi,he',Nat.mul_le_mul_left k
    (removals (P i) (kept (P i) ρ 1 J) (closeSet (P i) (Power28.radius ρ A (P i).card)))]

end Directions.BandGap.Escape28

