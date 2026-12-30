/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalPlace

/-!
# Translation-covariant selection of a triple of active labels

The rule is based only on the set of active time indices. Empty indices
are assigned an actual nearby direction by the same relative enumeration.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Function
open scoped Classical

namespace Directions.BandGap.Lift.Projective

abbrev Tag := ℤ × ℤ × ℤ

def translate (s : ℤ) (p : Tag) : Tag := (s+p.1,s+p.2.1,s+p.2.2)

def eligible (E : ℤ → Prop) (p : Tag) :=
  E p.1 ∧ E p.2.1 ∧ E p.2.2 ∧ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

def shift (E : ℤ → Prop) (j : ℤ) (i : ℤ) := E (j+i)

def candidate (E : ℤ → Prop) (n : ℕ) :=
  eligible E (Denumerable.ofNat Tag n) ∨ ¬∃ p, eligible E p

theorem available (E : ℤ → Prop) : ∃ n, candidate E n := by
  by_cases h : ∃ p, eligible E p
  · obtain ⟨p,hp⟩ := h
    exact ⟨Encodable.encode p,Or.inl (by rwa [Denumerable.ofNat_encode])⟩
  exact ⟨0,Or.inr h⟩

def pick (E : ℤ → Prop) : Tag := Denumerable.ofNat _ (Nat.find (available E))

def anchor (E : ℤ → Prop) (j : ℤ) := translate j (pick (shift E j))

def fill (E : ℤ → Prop) (j : ℤ) : ℤ := if E j then j else (anchor E j).1

variable {E E' : ℤ → Prop} {s j : ℤ}

theorem anchored (he : ∃ p, eligible E p) (j : ℤ) : eligible E (anchor E j) := by
  have he' : ∃ p, eligible (shift E j) p := by
    obtain ⟨p,hp⟩ := he
    exact ⟨translate (-j) p,by simpa [eligible,translate,shift] using hp⟩
  have hh : eligible (shift E j) (pick (shift E j)) :=
    (Nat.find_spec (available (shift E j))).resolve_right (not_not.mpr he')
  simpa only [eligible,anchor,shift,translate,ne_eq,add_right_inj] using hh

theorem filled (he : ∃ p, eligible E p) (j : ℤ) : E (fill E j) := by
  by_cases hj : E j
  · rwa [fill,ite_eq_left hj]
  rw [fill,ite_eq_right hj]
  exact (anchored he j).1

theorem fill_eq (hj : E j) : fill E j = j := ite_eq_left hj

theorem anchor_shift (he : ∀ i, E' i ↔ E (s+i)) (j : ℤ) :
    translate s (anchor E' j) = anchor E (s+j) := by
  have h : shift E' j = shift E (s+j) := funext fun i => propext (by
    rw [shift,shift,he,add_assoc])
  simp [anchor,h,translate,add_assoc]

theorem fill_shift (he : ∀ i, E' i ↔ E (s+i)) (j : ℤ) :
    s + fill E' j = fill E (s+j) := by
  have h := congrArg Prod.fst (anchor_shift he j)
  by_cases h₁ : E' j
  · rw [fill_eq h₁,fill_eq ((he j).mp h₁)]
  rw [fill,ite_eq_right h₁,fill,ite_eq_right (mt (he j).mpr h₁)]
  exact h

section Measurable

variable {Ω : Type*} [MeasurableSpace Ω] {E : Ω → ℤ → Prop}

theorem measurable_pick (h : ∀ j, MeasurableSet {ω | E ω j}) :
    Measurable (fun ω => pick (E ω)) := by
  have hm (p : Tag) : MeasurableSet {ω | eligible (E ω) p} :=
    (h _).inter ((h _).inter ((h _).inter (MeasurableSet.const _)))
  have hn : MeasurableSet {ω | ∃ p, eligible (E ω) p} := Tail.some_set hm
  exact Measurable.find (f:=fun n _ => Denumerable.ofNat Tag n)
    (p:=fun n ω => candidate (E ω) n) (fun _ => measurable_const)
    (fun _ => (hm _).union hn.compl) (fun ω => available (E ω))

theorem measurable_anchor (h : ∀ j, MeasurableSet {ω | E ω j}) (j : ℤ) :
    Measurable (fun ω => anchor (E ω) j) :=
  (measurable_of_countable (translate j)).comp
    (measurable_pick (E:=fun ω => shift (E ω) j) (fun i => h (j+i)))

theorem measurable_fill (h : ∀ j, MeasurableSet {ω | E ω j}) (j : ℤ) :
    Measurable (fun ω => fill (E ω) j) :=
  Measurable.ite (h j) measurable_const (measurable_anchor h j).fst

end Measurable
end Directions.BandGap.Lift.Projective
