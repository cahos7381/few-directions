module

public import Addenda.Angles.Grid28Evaluate

/-!
# Counting affine classes with a prescribed direction set

A direction is represented by the doubled angle. The function in this
statement takes the direction codes and cardinality alone, after finding
the order of the rotational stabilizer. It includes the centred cases.
-/

@[expose] public section

noncomputable section
open Finset Complex

namespace Directions
open scoped Classical Pointwise
open Phase Corona Bands Bands.Critical Bands.LatticeGrid

variable {D : Finset ℂ} {h k n p : ℕ}

/-- The exact answer in the entire dense window. The number of orbits
can be even, the rank can be one, and no circle is assumed. -/
theorem jamison_direction_count (hd : UnitSet D) (hh : 0<h) (he : Exact D h)
    (hp : 0<D.card) (hn : large n (D.card/h)) (hw : D.card+7≤2*n) :
    (realizations D n).Finite ∧
      (realizations D n).ncard=evaluate (Corona.labels D h) h n := by
  have hc := labels_count hd he.periodic hh
  have hq : D.card/h=(Corona.labels D h).card := by rw [←hc,Nat.mul_div_cancel _ hh]
  have hg : D.card=D.card/h*h := by rw [hq,hc]
  have hq' : 0<D.card/h := by
    by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf,zero_mul] at hg
    omega
  exact ⟨direction_finite hd hh he hg hq' hn (by rwa [←hg]),directions_evaluate hd hh he hp hn hw⟩

/-- Exact value on the unique maximizer for ranks at least three.
The same formula holds for the specified grid of rank one or two. -/
theorem jamison_grid_count (hk : 0<k) (hh : 0<h) (hl : n≤k*h+1)
    (hn : large n (2*k-1)) (hw : (2*k-1)*h+7≤2*n) :
    (realizations (grid k h) n).ncard=gridCount k h n :=
  grid_formula hk hh hl hn hw

def directionScores (k h n : ℕ) := insert (gridCount k h n) (planarScores k h n)

theorem jamison_all_direction_counts (hh : 0<h) (hk : 3≤k) (hn : large n (2*k-1))
    (hw : (2*k-1)*h+7≤2*n) (hl : n≤k*h) :
    p∈directionScores k h n ↔
      ∃ D : Finset ℂ, UnitSet D ∧ Exact D h ∧ D.card=(2*k-1)*h ∧
        (realizations D n).ncard=p := by
  rw [directionScores,←grid_formula (by omega) hh (by omega) hn hw]
  exact jamison_direction_spectrum hh hk hn hw hl

theorem jamison_grid_maximum (hh : 0<h) (hk : 3≤k) (hn : large n (2*k-1))
    (hw : (2*k-1)*h+7≤2*n) (hl : n≤k*h) :
    IsGreatest {p | ∃ D : Finset ℂ, UnitSet D ∧ Exact D h ∧ D.card=(2*k-1)*h ∧
      (realizations D n).ncard=p} (gridCount k h n) := by
  rw [←grid_formula (by omega) hh (by omega) hn hw]
  exact jamison_direction_ambiguity hh hk hn hw hl

end Directions

