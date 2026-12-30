module

public import Addenda.Configurations.PeriodRangePairs

/-!
# All joint values of dimension and period for labelled cyclic sum tables
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open AngleGrid AngleRay AngleSieve AngleFlat PeriodRange
variable {q d : ℕ}

/-- The zero label is fixed. The other n labels are distinct and different from zero. -/
theorem jamison_period_range :
    (∃ f : Fin (n+1) → ℝ,AngleGrid.normalized 0 f ∧ Function.Injective f ∧
       degrees f=q ∧ period 0 f=d) ↔
    q≤n ∧ 0<d ∧ d≤2^(n-q) ∧ (q=0 → n+1≤d) :=
  attained_iff

theorem jamison_rigid_range :
    (∃ f : Fin (n+1) → ℝ,AngleGrid.normalized 0 f ∧ Function.Injective f ∧
      ¬mobile 0 f ∧ period 0 f=d) ↔ n+1≤d ∧ d≤2^n := by
  constructor
  · rintro ⟨f,hf,hi,hm,rfl⟩
    have hz : degrees f=0 := Nat.eq_zero_of_not_pos (mt (degrees_iff hf).mp hm)
    have h := jamison_period_range.mp ⟨f,hf,hi,hz,rfl⟩
    exact ⟨h.2.2.2 rfl,by simpa using h.2.2.1⟩
  rintro ⟨hl,hr⟩
  obtain ⟨f,hf,hi,hq,hp⟩ := jamison_period_range (n:=n) (q:=0) (d:=d) |>.mpr
    ⟨by omega,by omega,by simpa using hr,fun _ => hl⟩
  exact ⟨f,hf,hi,fun hm => by have := (degrees_iff hf).mpr hm;omega,hp⟩

/-- Every possible least eventual period of a mobile table is realized in dimension one. -/
theorem jamison_mobile_range :
    (∃ f : Fin (n+1) → ℝ,AngleGrid.normalized 0 f ∧ Function.Injective f ∧
      mobile 0 f ∧ period 0 f=d) ↔ 0<d ∧ 2*d≤2^n := by
  constructor
  · rintro ⟨f,hf,hi,hm,rfl⟩
    exact ⟨period_pos ..,by simpa [tinyCost] using half_period hf hm⟩
  rintro ⟨hd,he⟩
  have hn : 1≤n := by
    by_contra! h
    rw [show n=0 by omega,pow_zero] at he
    omega
  have hr : d≤2^(n-1) := by
    rw [←Nat.sub_add_cancel hn,pow_succ] at he
    omega
  obtain ⟨f,hf,hi,hq,hp⟩ := jamison_period_range (n:=n) (q:=1) (d:=d) |>.mpr
    ⟨hn,hd,hr,by omega⟩
  exact ⟨f,hf,hi,(degrees_iff hf).mp (by omega),hp⟩

theorem jamison_period_pair_count (n : ℕ) :
    ((PeriodRange.pairs n).card+(n+1)=2^(n+1)) ∧
    (∀ q d,⟨q,d⟩∈PeriodRange.pairs n ↔ attained n q d) :=
  ⟨card_pairs n,fun _ _ => mem_pairs⟩

end Directions
