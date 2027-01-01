/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalChart

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! All angular gaps are saturated. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

namespace Chart

variable (C : Chart)

theorem left_est : C.a.card + C.d 0 ≤ idx C.D 0 + 1 := by
  apply C.left.card.trans
  exact Nat.add_le_add_right (card_image_le) _

theorem right_est : C.a.card + C.d C.last ≤ revIdx C.D (C.b C.last) + 1 := by
  have h := (C.right C.final).card
  rw [C.balance _ C.final] at h
  exact h.trans (Nat.add_le_add_right card_image_le _)

theorem inside_est (hi : i+1 < C.r) :
    idx C.D (C.b i) + C.d i + C.d (i+1) ≤ idx C.D (C.b (i+1)) := by
  have h : (segment C.D (C.b i) (C.b (i+1))).card ≤
      (gap C.D (C.b i) (C.b (i+1))).card := card_image_le
  have hg := gap_card (C.along i (by omega)) (C.strict _ _ (show i < i+1 by omega) hi)
  have hh := (C.between (show i < i+1 by omega) hi).card
  rw [C.balance i (by omega)] at hh
  unfold d
  omega

def defect (i : ℕ) : ℤ := (idx C.D (C.b i):ℤ) + 1 - C.a.card - 2 * C.tally i - C.d i

theorem first_nonneg : 0 ≤ C.defect 0 := by
  have h := C.left_est
  unfold defect
  rw [C.base,show C.tally 0 = 0 by simp [tally]]
  omega

theorem last_nonpos : C.defect C.last ≤ 0 := by
  have hh := C.tally_cost
  have he : C.tally C.r = C.tally C.last + C.d C.last := by
    rw [←C.tally_succ,C.last_succ]
  rw [he] at hh
  have h := C.right_est
  have := idx_add (C.along _ C.final)
  unfold defect
  omega

theorem defect_mono (hij : i ≤ j) (hj : j < C.r) : C.defect i ≤ C.defect j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    apply (ih (by omega)).trans
    unfold defect
    rw [C.tally_succ]
    have := C.inside_est hj
    omega

theorem exact_rank (hi : i < C.r) :
    idx C.D (C.b i) + 1 = C.a.card + 2*C.tally i + C.d i := by
  have hh := C.first_nonneg.trans (C.defect_mono (Nat.zero_le i) hi)
  have he := (C.defect_mono (i:=i) (by have := C.last_succ;omega) C.final).trans C.last_nonpos
  unfold defect at *
  omega

theorem first_rank : idx C.D 0 + 1 = C.a.card + C.d 0 := by
  simpa [C.base,tally] using C.exact_rank C.some

theorem first_sat : Saturated C.a (C.U 0) (leftWing C.D) := by
  have h : (leftWing C.D).card ≤ idx C.D 0 := card_image_le
  exact ⟨C.left,le_antisymm ((Nat.add_le_add_right h 1).trans C.first_rank.le) C.left.card⟩

theorem first_sat' : Saturated C.a' (C.V 0) (leftWing C.D) := by
  refine ⟨C.left',?_⟩
  rw [C.balance _ C.some,C.count]
  exact C.first_sat.full

theorem last_sat : Saturated C.a (C.V C.last) (rightWing C.D (C.b C.last)) := by
  have hh := C.tally_cost
  have he : C.tally C.r = C.tally C.last + C.d C.last := by
    rw [←C.tally_succ,C.last_succ]
  rw [he] at hh
  have := idx_add (C.along _ C.final)
  have := C.exact_rank C.final
  have h : (rightWing C.D (C.b C.last)).card ≤ revIdx C.D (C.b C.last) := card_image_le
  refine ⟨C.right C.final,le_antisymm ?_ (C.right C.final).card⟩
  rw [C.balance _ C.final]
  change _ ≤ _ + C.d C.last
  omega

theorem adjacent (hi : i+1 < C.r) :
    idx C.D (C.b (i+1)) = idx C.D (C.b i) + C.d i + C.d (i+1) := by
  have := C.exact_rank (show i < C.r by omega)
  have he := C.exact_rank hi
  rw [C.tally_succ] at he
  omega

theorem inside_sat (hi : i+1 < C.r) :
    Saturated (C.U (i+1)) (C.V i) (segment C.D (C.b i) (C.b (i+1))) := by
  have h : (segment C.D (C.b i) (C.b (i+1))).card ≤
      (gap C.D (C.b i) (C.b (i+1))).card := card_image_le
  have hg := gap_card (C.along i (by omega)) (C.strict _ _ (show i < i+1 by omega) hi)
  have hh := C.between (show i < i+1 by omega) hi
  refine ⟨hh,le_antisymm ?_ hh.card⟩
  rw [C.balance i (by omega)]
  have he := C.adjacent hi
  unfold d at he
  omega

theorem inside_sat' (hi : i+1 < C.r) :
    Saturated (C.V (i+1)) (C.U i) (segment C.D (C.b i) (C.b (i+1))) := by
  refine ⟨C.between' (show i < i+1 by omega) hi,?_⟩
  rw [C.balance _ hi,(C.inside_sat hi).full,C.balance i (by omega)]

theorem exact_split (hi : i+1 < C.r) (hz : z ∈ C.D) (hl : C.b i < z) (hu : z < C.b (i+1)) :
    ∃ u ∈ C.V i, ∃ v ∈ C.U (i+1), z = mix (C.b i) u (C.b (i+1)) v :=
  segment_repr (C.inside_sat hi) hz hl hu

end Chart

end Directions.Critical
