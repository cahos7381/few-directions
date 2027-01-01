/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Spectrum.HJCap

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Joint

open Label Fibres Levels RealModel GrowthTypes
open scoped Pointwise Topology

variable {d n m h D r s f N : ℕ} {B : Finset (Grid d)}
variable {T : Finset Point} {p z w : Point} {q : Fin d → ℂ} {L U : Finset ℂ}

theorem complex_criterion :
    ComplexAllowed d m h D ↔
    3≤m ∧ 2≤h ∧ h≤m ∧ (D=0 ∨ (h=d+1 ∧ D<m-1) ∨ (d+2≤h ∧ h≤cap d D)) := by
  by_cases hh : h=0
  · subst h
    simp [ComplexAllowed]
  unfold ComplexAllowed
  rw [le_cap_iff (Nat.pos_of_ne_zero hh)]

theorem complex_heights (hd : 1≤d) (m h D : ℕ) :
    (∃ T : Finset Point, T.card=m ∧ (Free.heights T).card=h ∧
      (∀ w∈T,w.2≠0) ∧ ¬Flat T ∧ Free.limitAt T d D) ↔
    3≤m ∧ 2≤h ∧ h≤m ∧ (D=0 ∨ (h=d+1 ∧ D<m-1) ∨ (d+2≤h ∧ h≤cap d D)) :=
  (complex_spectrum hd).trans complex_criterion

theorem large_iff (hd : 1≤d) (hh : d+2≤h) (hm : h≤m) (hD : 0<D) :
    (∃ T : Finset Point, T.card=m ∧ (Free.heights T).card=h ∧
      (∀ w∈T,w.2≠0) ∧ ¬Flat T ∧ Free.limitAt T d D) ↔ h≤cap d D := by
  rw [complex_heights hd]
  omega

theorem even_hole (hd : 1≤d) (hD : 0<D) (he : Even D)
    (hl : 2*(d+D+1)<h) (hu : h≤6*d+3*D) (hm : h≤m) :
    ComplexAllowed d m h D ∧ ¬ComplexAllowed d m h (D+1) ∧ ComplexAllowed d m h (D+2) := by
  have hp := even_cap d hD he
  have hp' := even_cap d (by omega : 0<D+2) (he.add (by decide))
  have ho : Odd (D+1) := by
    obtain ⟨k,rfl⟩ := he
    exact ⟨k,by omega⟩
  have hq := odd_cap d ho
  simp only [complex_criterion]
  omega

end Toric.Joint

end ComplexGap


end Directions.Critical
