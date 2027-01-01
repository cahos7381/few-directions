/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Simplex.SimplexCap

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

/-- A finite budget for all points that can leave the set under a generator.
Overlap and unused budget are allowed. -/
def Covers (A E : Finset V) (v : Fin d → V) : Prop :=
  ∀ a ∈ A, ∀ i, a + v i ∈ A ∨ a + v i ∈ E

variable {w : Fin (d+1) → V}

theorem height (hw : LinearIndependent ℚ w) :
    ∃ f : V →ₗ[ℚ] ℚ, f (w 0) = 1 ∧ ∀ i : Fin d, f (w i.succ) = 0 := by
  let S := Set.range (@Fin.succ d)
  have h : (0 : Fin (d+1)) ∉ S := by
    rintro ⟨i, hi⟩
    exact i.succ_ne_zero hi
  let U := Submodule.span ℚ (w '' S)
  obtain ⟨f, hf, h₀⟩ := LinearMap.exists_extend_of_notMem
    (0 : U →ₗ[ℚ] ℚ) (hw.notMem_span_image h) 1
  refine ⟨f, h₀, fun i => ?_⟩
  have hi : w i.succ ∈ U := Submodule.subset_span
    (Set.mem_image_of_mem w (Set.mem_range_self i))
  exact LinearMap.congr_fun hf ⟨w i.succ, hi⟩

theorem Covers.nonempty (h : Covers A E w) (hw : LinearIndependent ℚ w)
    (ha : A.Nonempty) : E.Nonempty := by
  obtain ⟨f, h₀, _⟩ := height hw
  obtain ⟨a, ha, hmax⟩ := A.exists_max_image f ha
  refine ⟨a + w 0, (h a ha 0).resolve_left fun hein => ?_⟩
  have hh := hmax _ hein
  rw [map_add, h₀] at hh
  linarith

/-- Split off a minimum-height layer. The remaining boundary contains at least
as many points as the removed layer because adding the first generator sends
the entire set injectively past that layer. -/
theorem Covers.split (h : Covers A E w) (hw : LinearIndependent ℚ w)
    (ha : A.Nonempty) :
    ∃ L B R T : Finset V, L.Nonempty ∧ R ⊂ A ∧
      L.card + R.card = A.card ∧ B.card + T.card = E.card ∧
      L.card ≤ T.card ∧ Covers L B (w ∘ Fin.succ) ∧ Covers R T w := by
  obtain ⟨f, h₀, hi⟩ := height hw
  obtain ⟨a₀, ha₀, hmin⟩ := A.exists_min_image f ha
  let p := fun a => f a = f a₀
  let L := A.filter p
  let B := E.filter p
  let R := A.filter fun a => ¬p a
  let T := E.filter fun a => ¬p a
  have hA : L.card + R.card = A.card := card_filter_add_card_filter_not p
  have hE : B.card + T.card = E.card := card_filter_add_card_filter_not p
  refine ⟨L, B, R, T, ⟨a₀, mem_filter.mpr ⟨ha₀, rfl⟩⟩,
    filter_ssubset.mpr ⟨a₀, ha₀, fun h' => h' rfl⟩, hA, hE, ?_, ?_, ?_⟩
  · have hcard : A.card ≤ (R ∪ T).card := by
      refine card_le_card_of_injOn (fun a => a + w 0) ?_
        (fun _ _ _ _ he => add_right_cancel he)
      intro a ha
      have hz : ¬p (a + w 0) := by
        unfold p
        rw [map_add, h₀]
        linarith [hmin a ha]
      exact mem_union.mpr ((h a ha 0).imp (fun hm => mem_filter.mpr ⟨hm, hz⟩)
        (fun hm => mem_filter.mpr ⟨hm, hz⟩))
    have := hcard.trans (card_union_le R T)
    omega
  · intro a ha i
    obtain ⟨ha, hp⟩ := mem_filter.mp ha
    have hp' : p (a + w i.succ) := by
      unfold p
      rw [map_add, hi, add_zero]
      exact hp
    exact (h a ha i.succ).imp (fun hm => mem_filter.mpr ⟨hm, hp'⟩)
      (fun hm => mem_filter.mpr ⟨hm, hp'⟩)
  · intro a ha i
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

end Simplex

end ComplexGap


end Directions.Critical
