/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemRows
public import Odd31.Segments.SystemAxes
public import Odd31.Segments.SystemPolygon
public import Odd31.Segments.SystemSporadic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The four and only four critical obstructions to a complete system of non-avoiding primitive segments. -/

variable {P : Finset ℂ}

theorem FourFamilies.system (h : FourFamilies P) : HasCompleteSystem P := by
  rcases h with (h|h|h)|h
  · exact h.system
  · exact h.system
  · exact h.system
  exact h.system

/-- There are exactly four affine classes of odd critical point sets with
no complete system. Their sizes in list order are 15, 17, 23 and 17. -/
theorem critical_system_iff :
    Critical P ∧ ¬HasCompleteSystem P ↔ SystemObstruction P := by
  rw [system_obstruction_iff]
  exact ⟨fun h => ⟨h.1,fun hf => h.2 hf.system,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem system_iff_not_obstruction (hc : Critical P) :
    HasCompleteSystem P ↔ ¬ SystemObstruction P :=
  ⟨fun h ho => ho.fails h,fun h => by
    by_contra hn
    exact h (critical_system_iff.mp ⟨hc,hn⟩)⟩

theorem system_obstruction_count :
    {A | ∃ P : Finset ℂ, Critical P ∧ ¬HasCompleteSystem P ∧ affineClass P = A}.ncard = 4 := by
  have he : {A | ∃ P : Finset ℂ, Critical P ∧ ¬HasCompleteSystem P ∧ affineClass P=A} =
      sporadicClasses (fun P => ¬HasCompleteSystem P) := by
    ext A
    constructor
    · rintro ⟨P,h,hp,rfl⟩
      exact ⟨P,h,fun hf => hp hf.system,hp,rfl⟩
    rintro ⟨P,h,_,hp,rfl⟩
    exact ⟨P,h,hp,rfl⟩
  rw [he,sporadic_obstruction_count]

theorem obstruction_card (h : SystemObstruction P) :
    P.card = 15 ∨ P.card = 17 ∨ P.card = 23 := by
  obtain ⟨Q,hQ,F,rfl⟩ := h
  have hh := List.mem_map_of_mem (f:=Finset.card) hQ
  rw [obstruction_sizes,card_image_of_injective _ F.injective] at hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  tauto

theorem system_of_other_size (hc : Critical P) (ha : P.card ≠ 15) (hb : P.card ≠ 17)
    (hd : P.card ≠ 23) : HasCompleteSystem P := by
  apply (system_iff_not_obstruction hc).mpr
  exact fun h => (obstruction_card h).elim ha (fun h' => h'.elim hb hd)

theorem system_of_large (hc : Critical P) (hn : 24 ≤ P.card) : HasCompleteSystem P :=
  system_of_other_size hc (by omega) (by omega) (by omega)

end Directions.Critical
