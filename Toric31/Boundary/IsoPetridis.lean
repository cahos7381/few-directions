/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Boundary.IsoBM

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Lattice
open Real
open scoped Pointwise Topology
variable {d m n k : ℕ} {a b c x y z t : ℝ}

variable {V : Type*} [AddCommGroup V] [DecidableEq V]
variable {X B : Finset V}

private theorem represent (h₀ : 0 ∈ B) {x : V}
    (hx : x ∈ AddSubgroup.closure (B : Set V)) :
    ∃ (m : ℕ) (a : V), a ∈ m • B ∧ x + a ∈ m • B := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨1, 0, by simpa, by simpa using hx⟩
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨m, a, ha, hxa⟩ := ihx
    obtain ⟨n, b, hb, hyb⟩ := ihy
    refine ⟨m+n, a+b, ?_, ?_⟩
    · rw [add_nsmul]
      exact Finset.add_mem_add ha hb
    · rw [add_nsmul, add_add_add_comm]
      exact Finset.add_mem_add hxa hyb
  | neg x _ ih =>
    obtain ⟨m, a, ha, hxa⟩ := ih
    exact ⟨m, x+a, hxa, by rwa [neg_add_cancel_left]⟩

/-- Move a finite test shape into a single bounded iterated sumset by a
common translate. The number of steps is independent of the variable input. -/
theorem shift_into (h₀ : 0 ∈ B) (hgen : AddSubgroup.closure (B : Set V) = ⊤)
    (T : Finset V) : ∃ (m : ℕ) (a : V), a ∈ m • B ∧ T + {a} ⊆ m • B := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | @insert x T _ ih =>
    obtain ⟨n, b, hb, ht⟩ := ih
    obtain ⟨m, a, ha, hxa⟩ := represent h₀
      (show x ∈ AddSubgroup.closure (B : Set V) by rw [hgen]; trivial)
    refine ⟨m+n, a+b, ?_, ?_⟩
    · rw [add_nsmul]
      exact Finset.add_mem_add ha hb
    · intro z hz
      obtain ⟨y, hy, w, hw, rfl⟩ := mem_add.mp hz
      rw [mem_singleton.mp hw, add_nsmul]
      rcases mem_insert.mp hy with rfl | hy
      · rw [← add_assoc]
        exact Finset.add_mem_add hxa hb
      · rw [add_left_comm]
        exact Finset.add_mem_add ha (ht (Finset.add_mem_add hy (mem_singleton_self _)))

def ratio (X B : Finset V) : ℝ := ((X+B).card:ℝ) / X.card

theorem ratio_nonneg (X B : Finset V) : 0 ≤ ratio X B := by unfold ratio; positivity

private theorem minimal (hx : X.Nonempty) (B : Finset V) :
    ∃ A ⊆ X, A.Nonempty ∧ ratio A B ≤ ratio X B ∧
      ∀ Y ⊆ A, (A+B).card * Y.card ≤ (Y+B).card * A.card := by
  let T := X.powerset.filter fun Y => Y.Nonempty
  have hmem : X ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hx⟩
  obtain ⟨A, ha, hm⟩ := T.exists_min_image (fun Y => ratio Y B) ⟨X, hmem⟩
  obtain ⟨hs, hh⟩ := mem_filter.mp ha
  have hsub := mem_powerset.mp hs
  refine ⟨A, hsub, hh, hm _ hmem, ?_⟩
  intro Y hy
  by_cases h : Y.Nonempty
  · have hp : 0 < (Y.card:ℝ) := by exact_mod_cast card_pos.mpr h
    have hq : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr hh
    have h' : ratio A B ≤ ratio Y B :=
      hm Y (mem_filter.mpr ⟨mem_powerset.mpr (hy.trans hsub), h⟩)
    exact_mod_cast (div_le_div_iff₀ hq hp).mp h'
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- A single subset works for all iteration lengths, by the
Plünnecke–Petridis inequality. -/
theorem petridis (hx : X.Nonempty) (B : Finset V) :
    ∃ A ⊆ X, A.Nonempty ∧
      ∀ n : ℕ, ((A + n • B).card:ℝ) ≤ (ratio X B)^n*A.card := by
  obtain ⟨A, hs, ha, hle, hm⟩ := minimal hx B
  have hA : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  refine ⟨A, hs, ha, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := pluennecke_petridis_inequality_add (n • B) hm
    rw [add_comm (n • B)] at hh
    rw [succ_nsmul, ← add_assoc, pow_succ', mul_assoc]
    calc
      _ ≤ ratio A B * (A + n • B).card := by
        rw [ratio, div_mul_eq_mul_div]
        exact (le_div_iff₀ hA).mpr (by exact_mod_cast hh)
      _ ≤ _ := mul_le_mul hle ih (by positivity) (ratio_nonneg _ _)

end Lattice

end ComplexGap


end Directions.Critical
