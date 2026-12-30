module

public import Addenda.Results.JamisonAmbiguity
public import Addenda.Counting.Corona28RunnerFringe

/-!
# The second exponential rate for direction reconstruction

Directions are represented by their doubled angles. Two samples are counted
once if they are equivalent by an invertible real affine transformation.
-/

@[expose] public section

noncomputable section
open Finset Complex

namespace Directions

open scoped Classical Pointwise
open Phase Corona Bands
variable {D T : Finset ℂ} {h k m n r : ℕ}


/-- The exponent is sharp on two congruence classes of k. -/
theorem jamison_critical_second (ht : UnitSet T) (hr : RigidChoice T)
    (hw : 2*k=T.card+1) (hk : 3≤k) (hn : ¬Punctured T k) :
    2*(catalogue T).card * 2^(k-k/3-9) < (primitiveWords k).card ∧
      (catalogue T).card ≤ 112*2^(k/3) :=
  ⟨Critical.strength ht hr hw hk hn,Critical.residual ht hr hw (by omega) hn⟩

theorem jamison_critical_examples (hr : 0<r) :
    (∃ T:Finset ℂ, UnitSet T ∧ RigidChoice T ∧ ¬Punctured T (3*r) ∧
      T.card+1=6*r ∧ (catalogue T).card=(primitiveWords r).card) ∧
    (∃ T:Finset ℂ, UnitSet T ∧ RigidChoice T ∧ ¬Punctured T (3*r+1) ∧
      T.card+1=2*(3*r+1) ∧ (catalogue T).card=2^(r+1)) :=
  ⟨runner_exists hr,fringe_cubic hr⟩

theorem jamison_direction_second (hd : UnitSet D) (hh : 0<h) (he : Exact D h)
    (hm : D.card=(2*k-1)*h) (hk : 2≤k) (hn : large n (2*k-1))
    (hw : (2*k-1)*h+7≤2*n) (hs : ¬GridForm D k h) :
    (realizations D n).ncard ≤ 56*2^(k/3)*Bands.turns (k*h) h n := by
  obtain ⟨T,ht,hr,hd',hc⟩ := quotient_label hd hh he (by
    rw [hm];exact Nat.mul_pos (by omega) hh)
  have hq := Nat.mul_right_cancel hh (hm.symm.trans hc)
  rw [hd',grid_iff (by omega : 0<k) hh ht] at hs
  rw [hd']
  rw [hq] at hn hw
  exact Critical.upper_rate ht hr hh (by omega) hk hn hw hs

theorem jamison_direction_lift (ht : UnitSet T) (hr : RigidChoice T)
    (hs : ¬Punctured T k) (hk : 2*k=T.card+1) (hh : 0<h)
    (hn : large n (2*k-1)) (hw : (2*k-1)*h+7≤2*n) :
    ∃ D : Finset ℂ, UnitSet D ∧ Exact D h ∧ D.card=(2*k-1)*h ∧ ¬GridForm D k h ∧
      (catalogue T).card*Bands.turns (k*h) h n ≤ (realizations D n).ncard*4 ∧
      (realizations D n).ncard*2 ≤ (catalogue T).card*Bands.turns (k*h) h n := by
  have he : 2*k-1=T.card := by omega
  rw [he] at hn hw
  refine ⟨Palette h T,?_,palette_exact hh ht hr,by rw [palette_size hh ht,he],
    mt (grid_iff (by omega : 0<k) hh ht).mp hs,
    Critical.lower ht hr hh hk hn hw,Critical.upper ht hr hh hk hn hw hs⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  rw [norm_neg,ht.lifted hh _ hx]

/-- For k=3r+1 the lower bound has no asymptotic proviso in r. -/
theorem jamison_direction_examples (hr : 0<r) (hh : 0<h) (he : k=3*r+1)
    (hn : large n (2*k-1)) (hw : (2*k-1)*h+7≤2*n) :
    ∃ D : Finset ℂ, UnitSet D ∧ Exact D h ∧ D.card=(2*k-1)*h ∧ ¬GridForm D k h ∧
      2^(r-1)*Bands.turns (k*h) h n ≤ (realizations D n).ncard := by
  subst k
  obtain ⟨T,ht,hf,hs,hk,hc⟩ := fringe_cubic hr
  obtain ⟨D,hd,he',hm,hg,hl,-⟩ := jamison_direction_lift ht hf hs hk.symm hh hn hw
  refine ⟨D,hd,he',hm,hg,?_⟩
  rw [hc,show r+1=r-1+2 by omega,pow_add,mul_right_comm _ (2^2)] at hl
  exact Nat.le_of_mul_le_mul_right hl (by decide : 0<4)

end Directions
