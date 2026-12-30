module

public import Addenda.Configurations.PeriodRangeRow

/-!
# The mixed block realizes exactly the prescribed period
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PeriodRange

open scoped Classical
open AngleGrid AngleRay AngleSieve AngleFlat Matrix
variable {n m r q d h N J K L : ℕ} {S T : Finset ℕ} {ι κ : Type}
  {a i j k l : ι} {b : κ} {f g y : ι → ℝ} {w : κ → ℝ} {e : ι ≃ κ}
  {c : ℝ} {t : ℤ}
variable {η : ℕ → ι}
variable {X : S ⊕ Fin L → ℝ} {α : ℝ}

theorem row_zero (hs : seed S d) (L : ℕ) (α : ℝ) :
    block S d L α (origin hs L)=0 := by simp [origin,left]

theorem row_normal (hs : seed S d) (ha : α∈Set.Ioo (0:ℝ) (1/(L+1:ℝ))) :
    AngleGrid.normalized (origin hs L) (block S d L α) := by
  refine ⟨row_zero ..,?_⟩
  rintro (i|i)
  · rw [left]
    exact Turn.Residue.angle_mem (hs.lt i.property)
  rw [right]
  have hv : (i.val:ℝ)<L := by exact_mod_cast i.isLt
  have hu := (lt_div_iff₀ (by positivity : 0<(L:ℝ)+1)).mp ha.2
  exact ⟨mul_nonneg ha.1.le (by positivity), (mul_lt_mul_of_pos_left
    (add_lt_add_left hv 1) ha.1).trans hu⟩

theorem row_period (hs : seed S d) (hh : good (initialPos S d L) (speed S L) α) :
    period (origin hs L) (block S d L α)=d := by
  refine Nat.dvd_antisymm ?_ (locked_period hs (row_marked hs L α))
  apply index_dvd (z:=fun i => (numerator S L i:ℤ))
  apply integer_ties.mpr
  refine ⟨by simp [origin,numerator],fun i j k l t ht he => ?_⟩
  have hd : (d:ℝ)≠0 := by exact_mod_cast hs.pos.ne'
  have h := (hh i j k l t ht he).1
  unfold initialPos at h
  rw [←add_div,←add_div,div_eq_iff hd,add_mul,div_mul_cancel₀ _ hd] at h
  simpa only [Int.cast_natCast] using h

theorem left_zero (hs : seed S d)
    (hx : X∈space (origin hs L) (block S d L α)) (i : S) : X (.inl i)=0 := by
  simpa only [slot,dite_eq_left i.property] using
    vanish hs (row_marked hs L α) hx i.property

theorem speed_in (hs : seed S d) (hh : good (initialPos S d L) (speed S L) α) :
    speed S L∈space (origin hs L) (block S d L α) := by
  refine ⟨rfl,fun i j k l t ht he => ?_⟩
  rw [mul_zero,add_zero]
  exact (hh i j k l t ht he).2

end PeriodRange

end Directions
