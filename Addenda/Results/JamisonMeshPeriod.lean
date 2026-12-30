module

public import Addenda.Angles.AngleSieveWitness

/-!
# The exact-order spectrum of a labelled cyclic addition table
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open AngleGrid AngleRay AngleSieve
variable {ι : Type} [Fintype ι] {a : ι} {f : ι → ℝ}

theorem jamison_rigid_denominator (hf : AngleGrid.normalized a f) (hh : ¬mobile a f) :
    N∈AngleSieve.spectrum a f ↔ N=period a f :=
  rigid_iff hf hh

/-- Mobile cells fill all sufficiently large multiples of a single effectively known integer. -/
theorem jamison_mobile_denominator (hf : AngleGrid.normalized a f) (hh : mobile a f) :
    0<period a f ∧ period a f≤tinyCost (Fintype.card ι) ∧
    (∀ M∈AngleSieve.spectrum a f,period a f∣M) ∧
    (∀ M≥primitiveBound (Fintype.card ι),M∈AngleSieve.spectrum a f ↔ period a f∣M) ∧
    (∀ h : ℕ,(∃ H : ℕ,∀ M≥H,M∈AngleSieve.spectrum a f ↔ M+h∈AngleSieve.spectrum a f) ↔
      period a f∣h) :=
  ⟨period_pos _ _,period_le hf,fun _ => spectrum_dvd,fun _ => large hf hh,
    fun _ => spectrum_period hf hh⟩

theorem jamison_primitive_room (hf : AngleGrid.normalized a f) (hh : mobile a f)
    (hn : room (Fintype.card ι) N) : N∈AngleSieve.spectrum a f ↔ period a f∣N :=
  AngleSieve.fill hf hh hn

theorem jamison_denominator_escape (hf : AngleGrid.normalized a f) :
    mobile a f ↔ ∃ K∈AngleSieve.spectrum a f,tinyCost (Fintype.card ι)<K ∧
       K≤escapeBound (Fintype.card ι) (tinyCost (Fintype.card ι)) :=
  escape_iff hf

theorem jamison_primitive_range (hf : AngleGrid.normalized a f) (hh : mobile a f) (b : ℕ) :
    ∃ K∈AngleSieve.spectrum a f,b<K ∧ K≤escapeBound (Fintype.card ι) b :=
  bounded_escape hf hh b

end Directions
