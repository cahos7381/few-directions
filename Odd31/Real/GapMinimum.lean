/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Real.GapEquivalence
public import Odd31.RealTower.TowerInterpolate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! The extremal function is defined for every pair k ≥ 2 and r ≥ 3. -/

open MeasureGrowth

def attainable (k r : ℕ) : Set ℕ := {e | ∃ (P : Finset ℂ) (x y : ℂ),
  ¬Collinear ℝ (P : Set ℂ) ∧ x∈P ∧ y∈P ∧ x≠y ∧ ¬Pattern P x y ∧
  (sectionLine P x y).card=k ∧ P.card=k+r ∧ (lines P).card-k-1=e}

def minimum (k r : ℕ) := sInf (attainable k r)

variable {k r e : ℕ}

theorem supported (hk : 2≤k) (hr : 3≤r) :
    ∃ e∈attainable k r, (e:ℝ) * LogCost k r ≤ 8 * (max k r:ℕ) := by
  obtain ⟨P,hp,hx,hy,hs,hk',hr',hu⟩ := Tower.Uniform.all_sizes hk hr
  exact ⟨_,⟨P,0,1,hp,hx,hy,zero_ne_one,hs,hk',hr',rfl⟩,hu⟩

theorem realized (hk : 2≤k) (hr : 3≤r) : minimum k r ∈ attainable k r :=
  Nat.sInf_mem ⟨_,(supported hk hr).choose_spec.1⟩

theorem minimum_upper (hk : 2≤k) (hr : 3≤r) :
    (minimum k r:ℝ) * LogCost k r ≤ 8 * (max k r:ℕ) := by
  obtain ⟨e,he,hu⟩ := supported hk hr
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sInf_le he))
    (zero_le_one.trans (cost_one k r))).trans hu

theorem minimum_external (hk : 2≤k) (hr : 3≤r) : r ≤ 3*minimum k r := by
  obtain ⟨P,x,y,hp,hx,hy,hn,hs,hk',hr',he⟩ := realized hk hr
  exact (word_obstruction hp hx hy hn hk' (by omega : P.card-k=r)
    (by omega : (lines P).card≤k+minimum k r+1) hs).2.1

theorem line_size {P : Finset ℂ} {x y : ℂ} (hx : x∈P) (hy : y∈P) (hn : x≠y) :
    2 ≤ (sectionLine P x y).card := by
  refine one_lt_card.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩,y,mem_filter.mpr ⟨hy,det_self _⟩,hn⟩
  simp [det]

end Boundary

end Directions.Critical
