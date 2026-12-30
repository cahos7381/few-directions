module

public import Addenda.Asymptotics.Power28Rows

/-!
# Truncated power counts on the retained set of the limit theorem
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

variable {P W : Finset ℂ} {ρ r t : ℝ} {A D J L p j n : ℕ} {x : ℂ}

def radius (ρ : ℝ) (A n : ℕ) := ρ^(A*Nat.log 2 n)

def loadCost (A L : ℕ) := max (2^(L+5)) (96*A)

theorem mesh_index (j L : ℕ) :
    ∃ k ≥ L, 16*j ≤ 2^k ∧ 2^k ≤ 2^(L+5)*(j+1) := by
  let m := Nat.log 2 (j+1)
  have hm : 2^m ≤ j+1 := Nat.pow_log_le_self 2 (by omega)
  have h₁ : j+1 < 2^m*2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨L+5+m,by omega,?_,?_⟩
  · rw [pow_add]
    have h₂ : 32 ≤ (2:ℕ)^(L+5) :=
      Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 5 ≤ L+5 by omega)
    linarith only [h₁,Nat.mul_le_mul_right (2^m) h₂]
  rw [pow_add]
  exact Nat.mul_le_mul_left _ hm

theorem rate_from_radius (hp : 0 < ρ) (hu : ρ < 1)
    (hA : 0 < A) (hD : loadCost A L ≤ D)
    (hr : radius ρ A n < (ρ^D)^(j+1)) :
    ∃ k ≥ L, 16*j ≤ rate n k ∧ (ρ^D)^(j+1) ≤ mesh ρ k := by
  unfold radius at hr
  rw [← pow_mul] at hr
  have he : D*(j+1) < A*Nat.log 2 n := lt_of_not_ge fun he =>
    hr.not_ge (pow_le_pow_of_le_one hp.le hu.le he)
  have ha : 96*A ≤ D := (le_max_right _ _).trans hD
  have hv : 96*j ≤ Nat.log 2 n := by
    apply Nat.le_of_mul_le_mul_left _ hA
    linarith only [he,Nat.mul_le_mul_right (j+1) ha,Nat.zero_le A]
  obtain ⟨k,hk,hlo,hhi⟩ := mesh_index j L
  refine ⟨k,hk,le_min hlo ?_,?_⟩
  · rw [Nat.le_div_iff_mul_le (by decide)]
    linarith
  rw [← pow_mul]
  exact pow_le_pow_of_le_one hp.le hu.le
    (hhi.trans (Nat.mul_le_mul_right _ ((le_max_left _ _).trans hD)))

theorem kept_count (hp : 0 < ρ) (hu : ρ < 1)
    (hA : 0 < A) (hD : loadCost A L ≤ D)
    (hr : radius ρ A P.card < (ρ^D)^(j+1)) (hx : x ∈ kept P ρ p L) :
    (2^j)^16 * (others P ((ρ^D)^(j+1)) x).card ≤ P.card := by
  obtain ⟨k,hk,hlo,hhi⟩ := rate_from_radius hp hu hA hD hr
  have hsub : others P ((ρ^D)^(j+1)) x ⊆ others P (mesh ρ k) x :=
    erase_subset_erase x (node_mono P x hhi)
  rw [← pow_mul,mul_comm j]
  exact (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (hlo.trans (le_max_left _ _)))
    (card_le_card hsub)).trans ((mem_filter.mp hx).2 _ hk)

/-- The initial mesh index only affects the number of quota levels skipped.
All radii used below have exponents independent of the initial mesh index. -/
def waitLevel (L : ℕ) := (2:ℕ)^(2^L)

theorem delayed_count (hp : 0 < ρ) (hu : ρ < 1)
    (hA : 0 < A) (hD : loadCost A 0 ≤ D)
    (hr : radius ρ A P.card < (ρ^D)^(j+1)) (hx : x ∈ kept P ρ p L)
    (hw : waitLevel L ≤ 2^j) :
    (2^j)^16 * (others P ((ρ^D)^(j+1)) x).card ≤ P.card := by
  obtain ⟨k,_,hlo,hhi⟩ := rate_from_radius hp hu hA hD hr
  have hj : 2^L ≤ j := le_of_not_gt fun h =>
    hw.not_gt (pow_lt_pow_right₀ (show 1 < (2:ℕ) by decide) h)
  have hk : L ≤ k := by
    have hh := hlo.trans (show rate P.card k ≤ 2^k from min_le_left _ _)
    exact le_of_not_gt fun h => (show 2^L ≤ 2^k by omega).not_gt
      (pow_lt_pow_right₀ (show 1 < (2:ℕ) by decide) h)
  have hsub : others P ((ρ^D)^(j+1)) x ⊆ others P (mesh ρ k) x :=
    erase_subset_erase x (node_mono P x hhi)
  rw [← pow_mul,mul_comm j]
  exact (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (hlo.trans (le_max_left _ _)))
    (card_le_card hsub)).trans ((mem_filter.mp hx).2 _ hk)

theorem local_kept (hp : 0 < ρ) (hu : ρ < 1)
    (hA : 0 < A) (hD : loadCost A 0 ≤ D)
    (hr : radius ρ A P.card ≤ t^2) (p J L : ℕ) :
    Local P (kept P ρ p L ∩ weak P t J) (radius ρ A P.card) (ρ^D) (J+waitLevel L) := by
  refine ⟨inter_subset_left.trans (filter_subset _ _),?_,?_⟩
  · intro x hx
    exact ((card_le_card (node_mono P x hr)).trans
        (mem_filter.mp (mem_inter.mp hx).2).2).trans (Nat.le_add_right _ _)
  intro j hw hj x hx
  exact delayed_count hp hu hA hD hj (mem_inter.mp hx).1 ((Nat.le_add_left _ _).trans hw)

end Directions.BandGap.Escape28.Power28

