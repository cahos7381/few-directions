module

public import Addenda.Counting.Critical28Geometry

/-!
# Exact multiplicities in the inverse direction problem

The integer recursion returns every possible value for a prescribed odd
number of orbits. It also gives the second highest value without testing
any real parameters or candidate point sets.
-/

@[expose] public section

noncomputable section
open Finset Complex

namespace Directions

open scoped Classical Pointwise
open Phase Corona Bands Bands.Critical
variable {D T : Finset ℂ} {h k n p : ℕ}

theorem jamison_root_spectrum (hk : 3≤k) :
    p∈rootScores k ↔ ∃ T : Finset ℂ, UnitSet T ∧ RigidChoice T ∧ 2*k=T.card+1 ∧
      (catalogue T).card=p := score_exact hk

theorem jamison_direction_reconstruction (ht : UnitSet T) (hr : RigidChoice T)
    (hh : 0<h) (hk : 3≤k) (he : 2*k=T.card+1) (hn : large n T.card)
    (hw : T.card*h+7≤2*n) (hs : ¬Punctured T k) (hl : n≤k*h) :
    (realizations (Palette h T) n).ncard=score k h n (Critical.count T,mirror T) :=
  fixed_score ht hr hh (by omega) he hn hw hs hl

theorem jamison_direction_below_grid (hh : 0<h) (hk : 3≤k) (hn : large n (2*k-1))
    (hw : (2*k-1)*h+7≤2*n) (hl : n≤k*h) :
    p∈planarScores k h n ↔
      ∃ D : Finset ℂ, UnitSet D ∧ Exact D h ∧ D.card=(2*k-1)*h ∧
        ¬GridForm D k h ∧ (realizations D n).ncard=p :=
  planar_exact hh hk hn hw hl

def secondDirections (k h n : ℕ) :=
  (planarScores k h n).max' (insert_nonempty _ _)

theorem jamison_direction_runner (hh : 0<h) (hk : 3≤k) (hn : large n (2*k-1))
    (hw : (2*k-1)*h+7≤2*n) (hl : n≤k*h) :
    IsGreatest {m | ∃ D : Finset ℂ, UnitSet D ∧ Exact D h ∧ D.card=(2*k-1)*h ∧
      ¬GridForm D k h ∧ (realizations D n).ncard=m} (secondDirections k h n) := by
  refine ⟨(planar_exact hh hk hn hw hl).mp (max'_mem _ _),?_⟩
  intro a ha
  exact le_max' _ _ ((planar_exact hh hk hn hw hl).mpr ha)

theorem jamison_direction_spectrum (hh : 0<h) (hk : 3≤k) (hn : large n (2*k-1))
    (hw : (2*k-1)*h+7≤2*n) (hl : n≤k*h) :
    p∈insert (realizations (grid k h) n).ncard (planarScores k h n) ↔
      ∃ D : Finset ℂ, UnitSet D ∧ Exact D h ∧ D.card=(2*k-1)*h ∧
        (realizations D n).ncard=p := by
  rw [mem_insert,planar_exact hh hk hn hw hl]
  constructor
  · rintro (rfl|⟨D,hd,he,hc,-,hf⟩)
    · obtain ⟨hu,he,hc⟩ := grid_info (by omega : 0<k) hh
      exact ⟨_,hu,he,hc,rfl⟩
    exact ⟨_,hd,he,hc,hf⟩
  rintro ⟨D,hd,he,hc,rfl⟩
  by_cases hs : GridForm D k h
  · exact Or.inl ((jamison_direction_unique hd hh he hc hk hn hw hl).mpr hs)
  exact Or.inr ⟨_,hd,he,hc,hs,rfl⟩

end Directions

