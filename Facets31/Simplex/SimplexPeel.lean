/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Simplex.SimplexStrict

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Simplex
open Real
open scoped Pointwise
variable {d k n m : ℕ} {x y z h : ℝ}

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {A E : Finset V} {v : Fin d → V}

variable {w : Fin (d+1) → V}

/-- In equality, the bottom layer is itself extremal. Each higher point has
a predecessor, and this predecessor can take every horizontal step in `A`. -/
theorem Covers.peel (h : Covers A E w) (hw : LinearIndependent ℚ w)
    (hx : 1 ≤ x) (ha : rise (d+1) x = (A.card:ℝ)) (he : (E.card:ℝ) ≤ rise d (x+1)) :
    ∃ (f : V →ₗ[ℚ] ℚ) (L B : Finset V), f (w 0) = 1 ∧
      (∀ i : Fin d, f (w i.succ) = 0) ∧ L ⊆ A ∧
      rise d x = (L.card:ℝ) ∧ rise d (x+1) - rise d x = (B.card:ℝ) ∧
      Covers L B (w ∘ Fin.succ) ∧
      ∀ a ∈ A, a ∉ L → ∃ b ∈ A, b + w 0 = a ∧ ∀ i : Fin d, b + w i.succ ∈ A := by
  have ha' : A.Nonempty := card_pos.mp (by
    exact_mod_cast (rise_pos (d+1) (by linarith : 0 < x)).trans_le ha.le)
  obtain ⟨f, h₀, hi⟩ := height hw
  obtain ⟨a₀, ha₀, hmin⟩ := A.exists_min_image f ha'
  let p := fun a => f a = f a₀
  let L := A.filter p
  let B := E.filter p
  let R := A.filter fun a => ¬p a
  let T := E.filter fun a => ¬p a
  have hA : L.card + R.card = A.card := card_filter_add_card_filter_not p
  have hE : B.card + T.card = E.card := card_filter_add_card_filter_not p
  have hln : 0 < L.card := card_pos.mpr ⟨a₀, mem_filter.mpr ⟨ha₀, rfl⟩⟩
  have hLB : Covers L B (w ∘ Fin.succ) := by
    intro a ha i
    obtain ⟨ha, hp⟩ := mem_filter.mp ha
    have hp' : p (a + w i.succ) := by
      unfold p
      rw [map_add, hi, add_zero]
      exact hp
    exact (h a ha i.succ).imp (fun hm => mem_filter.mpr ⟨hm, hp'⟩)
      (fun hm => mem_filter.mpr ⟨hm, hp'⟩)
  have hRT : Covers R T w := by
    intro a ha i
    obtain ⟨ha, hp⟩ := mem_filter.mp ha
    have h₁ : f a₀ < f a := lt_of_le_of_ne (hmin _ ha) (Ne.symm hp)
    have h₂ : 0 ≤ f (w i) := by
      cases i using Fin.cases with
      | zero => simp [h₀]
      | succ j => simp [hi]
    have hp' : ¬p (a + w i) := by
      unfold p
      rw [map_add]
      linarith
    exact (h a ha i).imp (fun hm => mem_filter.mpr ⟨hm, hp'⟩)
      (fun hm => mem_filter.mpr ⟨hm, hp'⟩)
  have hsub : A + {w 0} ⊆ R ∪ T := by
    intro a ha
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_add.mp ha
    rw [mem_singleton.mp hc]
    have hz : ¬p (b + w 0) := by
      unfold p
      rw [map_add, h₀]
      linarith [hmin b hb]
    exact mem_union.mpr ((h b hb 0).imp (fun hm => mem_filter.mpr ⟨hm, hz⟩)
      (fun hm => mem_filter.mpr ⟨hm, hz⟩))
  have hc := (card_le_card hsub).trans (card_union_le R T)
  rw [card_add_singleton] at hc
  have hat : L.card ≤ T.card := by omega
  have hfill : rise d x = (L.card:ℝ) ∧ L.card = T.card ∧
      rise d (x+1) - rise d x = (B.card:ℝ) := by
    by_cases hd : 0 < d
    · refine exact_layer hd hx hln hat (by rw [ha, ← Nat.cast_add, hA])
        (by rw [← Nat.cast_add, hE]; exact he) ?_ ?_
      · exact fun _ hu hu' => hLB.binomial hd (hw.comp _ (Fin.succ_injective d)) hu hu'.le
      · exact fun _ hy hy' => hRT.cap_bound hw hd hy hy'
    · have hh : (E.card:ℝ) ≤ 1 := by simpa [Nat.eq_zero_of_not_pos hd] using he
      have he' : E.card ≤ 1 := by exact_mod_cast hh
      simp [Nat.eq_zero_of_not_pos hd, show L.card = 1 by omega, show B.card = 0 by omega,
        show T.card = 1 by omega]
  have hu : A + {w 0} = R ∪ T := eq_of_subset_of_card_le hsub (by
    rw [card_add_singleton]
    apply le_trans (card_union_le _ _)
    omega)
  refine ⟨f, L, B, h₀, hi, filter_subset _ _, hfill.1, hfill.2.2, hLB, ?_⟩
  intro a ha hl
  have hr : a ∈ R := mem_filter.mpr ⟨ha, fun hp => hl (mem_filter.mpr ⟨ha, hp⟩)⟩
  obtain ⟨b, hb, c, hc, huh⟩ := mem_add.mp (hu.symm ▸ mem_union_left T hr : a ∈ A + {w 0})
  rw [mem_singleton.mp hc] at huh
  refine ⟨b, hb, huh, fun i => ?_⟩
  have hi : a + w i.succ ∈ A + {w 0} := by
    rw [hu]
    exact mem_union.mpr (hRT a hr i.succ)
  obtain ⟨u, hu, v, hv, heq⟩ := mem_add.mp hi
  rw [mem_singleton.mp hv, ← huh, add_right_comm b] at heq
  rwa [← add_right_cancel heq]

end Simplex

end ComplexGap


end Directions.Critical
