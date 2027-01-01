/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.RampBound

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

namespace Side

def classOf (R : Side) (a n l : ℕ) (x : ℂ) (b : ℕ) :=
  (bar a n).filter (R.flag l x b)

def cellOf (R : Side) (a n l i : ℕ) :=
  R.classOf a n l (R.x i) (bin l (R.v i))

def chosen (S : Finset ℕ) : ℕ := if h : S.Nonempty then S.min' h else 0

/-- Representative velocity of the marked rank cell of i. It is taken
from the empirical support to preserve the lower bound on velocities. -/
def rep (R : Side) (a n l i : ℕ) := chosen (R.cellOf a n l i)

variable {R : Side} {a n l m i j b c : ℕ} {x : ℂ}

theorem mem_class {R : Side} :
    i ∈ R.classOf a n l x b ↔ i ∈ bar a n ∧ R.x i = x ∧ bin l (R.v i) = b := by
  rw [classOf,mem_filter,R.flag_iff]

theorem mem_cell (R : Side) (a n l i j : ℕ) : j ∈ R.cellOf a n l i ↔
    j ∈ bar a n ∧ R.x j = R.x i ∧ bin l (R.v j) = bin l (R.v i) :=
  mem_class

theorem reflexive (R : Side) (l : ℕ) (hi : i ∈ bar a n) : i ∈ R.cellOf a n l i :=
  (R.mem_cell ..).mpr ⟨hi,rfl,rfl⟩

theorem cell_eq (hi : i ∈ R.classOf a n l x b) :
    R.cellOf a n l i = R.classOf a n l x b := by
  obtain ⟨_,hx,he⟩ := mem_class.mp hi
  rw [cellOf,hx,he]

theorem cell_mono (R : Side) (a n i : ℕ) (h : l ≤ m) : R.cellOf a n m i ⊆ R.cellOf a n l i := by
  intro j hj
  obtain ⟨hj,hx,hv⟩ := (R.mem_cell ..).mp hj
  exact (R.mem_cell ..).mpr ⟨hj,hx,bin_coarser (R.bounded j).1 (R.bounded i).1 h hv⟩

theorem cell_sub (hi : i ∈ R.classOf a n l x b) (h : l ≤ m) :
    R.cellOf a n m i ⊆ R.classOf a n l x b := by
  rw [←cell_eq hi]
  exact R.cell_mono a n i h

theorem filter_eq (hi : i ∈ R.classOf a n l x b) (h : l ≤ m) (he : bin m (R.v i)=c) :
    (R.classOf a n l x b).filter (fun j => bin m (R.v j) = c) = R.classOf a n m x c := by
  have hi' : R.x i = x := (mem_class.mp hi).2.1
  have hs := cell_sub hi h
  rw [cellOf,hi',he] at hs
  ext j
  rw [mem_filter]
  refine ⟨fun ⟨hj,hj'⟩ => ?_,fun hj => ⟨hs hj,(mem_class.mp hj).2.2⟩⟩
  obtain ⟨hj,hx,_⟩ := mem_class.mp hj
  exact mem_class.mpr ⟨hj,hx,hj'⟩

theorem rep_cell (R : Side) (l : ℕ) (hi : i ∈ bar a n) : R.rep a n l i ∈ R.cellOf a n l i := by
  rw [rep,chosen,dite_eq_left ⟨_,R.reflexive l hi⟩]
  exact min'_mem ..

theorem rep_class (hi : i ∈ R.classOf a n l x b) (h : l ≤ m) :
    R.rep a n m i ∈ R.classOf a n l x b :=
  cell_sub hi h (R.rep_cell m (mem_class.mp hi).1)

theorem rep_agree (hj : j ∈ R.cellOf a n m i) (h : l ≤ m) :
    R.rep a n l j = R.rep a n l i := by
  have hh : R.cellOf a n l j = R.cellOf a n l i := cell_eq (R.cell_mono a n i h hj)
  rw [rep,rep,hh]

theorem rep_equal (hi : i ∈ R.classOf a n m x b) (hj : j ∈ R.classOf a n m x b) (h : l ≤ m) :
    R.rep a n l j = R.rep a n l i := rep_agree (by rwa [cell_eq hi]) h

theorem rep_close (R : Side) (m : ℕ) (hi : i ∈ bar a n) :
    |R.v (R.rep a n (m+1) i) - R.v (R.rep a n m i)| ≤ discount m := by
  have h₁ := R.cell_mono a n i (Nat.le_succ m) (R.rep_cell (m+1) hi)
  have h₂ := R.rep_cell m hi
  exact bin_close (R.bounded _).1 (R.bounded _).1
    (((R.mem_cell ..).mp h₁).2.2.trans ((R.mem_cell ..).mp h₂).2.2.symm)

theorem rep_final (R : Side) (a n : ℕ) :
    ∀ᶠ l in atTop, ∀ i ∈ bar a n, R.v (R.rep a n l i) = R.v i := by
  have he : ∀ᶠ l in atTop, ∀ i ∈ bar a n, ∀ j ∈ bar a n,
      bin l (R.v j) = bin l (R.v i) → R.v j = R.v i := by
    apply (eventually_all_finset ..).mpr
    intro i _
    apply (eventually_all_finset ..).mpr
    intro j _
    by_cases h : R.v j = R.v i
    · exact Eventually.of_forall fun _ _ => h
    have hp : 0 < |R.v j-R.v i| := abs_pos.mpr (sub_ne_zero.mpr h)
    have hd := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    filter_upwards [(tendsto_order.mp hd).2 _ hp] with l hl
    exact fun h' => (hl.not_ge (bin_close (R.bounded _).1 (R.bounded _).1 h')).elim
  filter_upwards [he] with l hl i hi
  obtain ⟨hj,_,hh⟩ := (R.mem_cell ..).mp (R.rep_cell l hi)
  exact hl i hi _ hj hh

end Side

end Directions.BandGap.Lift.Polar
