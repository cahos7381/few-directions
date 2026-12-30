/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuExtend

/-!
# Four choices of the missing point in each model
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

def firstPin (i : Fin 5) (a : Fin 4) : ℕ :=
  if i = 0 then 2*a.val else 2*a.val-1

def lastPin (i : Fin 5) (a : Fin 4) : ℕ :=
  if a = 0 then 30 else if i = 0 then
    if a = 1 then 38 else if a = 2 then 44 else 48
  else if a = 1 then 39 else if a = 2 then 49 else 53

def pin (i : Fin 5) (a : Fin 4) := (phase i * firstPin i a)%60
def mate (i : Fin 5) (a : Fin 4) := (phase i * lastPin i a)%60

def block (i : Fin 5) (a : Fin 4) : Finset ℕ :=
  {pin i a,(60-pin i a)%60,mate i a,(60-mate i a)%60}

variable {a b : Fin 4}

theorem pin_mem (i : Fin 5) (a : Fin 4) : pin i a ∈ labels i := by
  fin_cases i <;> fin_cases a <;> decide

set_option maxHeartbeats 3000000 in
theorem in_block (i : Fin 5) : ∀ k ∈ labels i, ∃ a, k ∈ block i a := by
  fin_cases i <;> decide +kernel

theorem pin_unique (i : Fin 5) :
    ∀ a b, pin i b ∈ block i a → a = b := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1400000 in
theorem primary_picks (hw : IsPrimitiveRoot w 60) (a : Fin 4) :
    Through (primary w) (w^(firstPin 0 a)) (w^(lastPin 0 a)) := by
  have hh := phase_half hw
  have hp := cyclo_sixty hw
  have h0 : Through (primary w) (w^0) (w^30) := by
    rw [Through,(primary_real hw).real]
    unfold primary
    linear_combination (-w^18+w^12-1)*hh
  have h1 : Through (primary w) (w^2) (w^38) := by
    rw [Through,(primary_real hw).real]
    unfold primary
    linear_combination (-w^28+w^22-w^8)*hh + (w^12-w^10+w^8-w^6+w^4-w^2)*hp
  have h2 : Through (primary w) (w^4) (w^44) := by
    rw [Through,(primary_real hw).real]
    unfold primary
    linear_combination (-w^36+w^30-w^14+w^6-1)*hh + (-w^2+1)*hp
  have h3 : Through (primary w) (w^6) (w^48) := by
    rw [Through,(primary_real hw).real]
    unfold primary
    linear_combination (-w^42+w^36-w^18+w^12-w^6)*hh
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3

set_option maxHeartbeats 1400000 in
theorem shifted_picks (hw : IsPrimitiveRoot w 60) (a : Fin 4) :
    Through (shifted w) (w^(firstPin 1 a)) (w^(lastPin 1 a)) := by
  have hh := phase_half hw
  have hp := cyclo_sixty hw
  have h0 : Through (shifted w) (w^0) (w^30) := by
    rw [Through,(shifted_real hw).real]
    unfold shifted
    linear_combination (-w^19+w^11-1)*hh
  have h2 : Through (shifted w) (w^1) (w^39) := by
    rw [Through,(shifted_real hw).real]
    unfold shifted
    linear_combination (-w^29+w^21-w^9)*hh + (w^13-w^11+w^9-w^5+w^3-w)*hp
  have h3 : Through (shifted w) (w^3) (w^49) := by
    rw [Through,(shifted_real hw).real]
    unfold shifted
    linear_combination (-w^41+w^33-w^19+w^11-w^3)*hh
  have h4 : Through (shifted w) (w^5) (w^53) := by
    rw [Through,(shifted_real hw).real]
    unfold shifted
    linear_combination (-w^47+w^39-w^23+w^17-w^9)*hh + (w^7-w^5)*hp
  fin_cases a
  · exact h0
  · exact h2
  · exact h3
  · exact h4

theorem pick (hw : IsPrimitiveRoot w 60) (i : Fin 5) (a : Fin 4) :
    Through (radius w i) (w^pin i a) (w^mate i a) := by
  rw [pin,mate,phase_power hw,phase_power hw,pow_mul,pow_mul]
  by_cases h : i = 0
  · subst i
    rw [radius,ite_eq_left rfl,show phase 0 = 1 by decide,pow_one]
    exact primary_picks hw a
  rw [radius,ite_eq_right h,show firstPin i a = firstPin 1 a by simp [firstPin,h],
    show lastPin i a = lastPin 1 a by simp [lastPin,h]]
  exact shifted_picks (hw.pow_of_coprime _ (phase_coprime i)) a

theorem pin_model (w : ℂ) (i : Fin 5) (a : Fin 4) : w^pin i a ∈ model w i :=
  mem_image_of_mem _ (pin_mem i a)

theorem mate_eq (hw : IsPrimitiveRoot w 60) (i : Fin 5) (a : Fin 4) :
    partner (radius w i) (w^pin i a) = w^mate i a :=
  (pick hw i a).partner_eq (roots_unit (by decide) (model_roots hw i (pin_model w i a)))
    (radius_real hw i).off

end Directions.BandGap.Lift.Fu
