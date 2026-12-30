/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuExamples

/-!
# A projective graph with twelve inputs in the thirtieth roots
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate

namespace TwelvePanel
variable {w : ℂ}

def exampleMap (w : ℂ) : Form :=
  ⟨w^20,w^8+w^22+w^10,w^8+w^22+w^20,w^10⟩

def panel : Finset (ℕ × ℕ) :=
  {(0,0),(4,2),(10,6),(14,10),(18,16),(20,20),(26,34),(28,38),(32,44),(36,48),(42,52),(46,54)}

def table : Finset (ℕ × ℕ) := insert (23,27) (insert (53,57) panel)

def left (w : ℂ) (t : ℕ × ℕ) := w^t.1
def right (w : ℂ) (t : ℕ × ℕ) := w^t.2

set_option maxHeartbeats 3000000 in
theorem holds (hw : IsPrimitiveRoot w 60) (i : ℕ × ℕ) (hi : i∈table) :
    (exampleMap w).Holds (left w i) (right w i) := by
  have hh := phase_half hw
  have hp := cyclo_sixty hw
  have h0 : (exampleMap w).Holds (w^0) (w^0) := by
    simp only [Form.Holds,exampleMap]
    ring
  have h1 : (exampleMap w).Holds (w^4) (w^2) := by
    simp only [Form.Holds,exampleMap]
    ring
  have h2 : (exampleMap w).Holds (w^10) (w^6) := by
    simp only [Form.Holds,exampleMap]
    linear_combination (w^6-w^2-1)*hh + (w^12-w^10+w^8+1)*hp
  have h3 : (exampleMap w).Holds (w^14) (w^10) := by
    simp only [Form.Holds,exampleMap]
    linear_combination (w^14-w^6-w^4+w^2)*hh + (-w^6+2*w^4-w^2)*hp
  have h4 : (exampleMap w).Holds (w^18) (w^16) := by
    simp only [Form.Holds,exampleMap]
    linear_combination (w^24-w^10)*hh
  have h5 : (exampleMap w).Holds (w^20) (w^20) := by
    simp only [Form.Holds,exampleMap]
    linear_combination (w^30-w^10)*hh
  have h6 : (exampleMap w).Holds (w^26) (w^34) := by
    simp only [Form.Holds,exampleMap]
    linear_combination (w^50+w^26-w^20-w^18-w^16+w^14+w^12-w^4)*hh + (-w^10+w^8-w^6+w^4)*hp
  have h7 : (exampleMap w).Holds (w^28) (w^38) := by
    simp only [Form.Holds,exampleMap]
    linear_combination (w^56+w^30-w^26-w^20+w^16-w^6-1)*hh + (w^10-w^8+w^6+w^4-w^2+1)*hp
  have h8 : (exampleMap w).Holds (w^32) (w^44) := by
    simp only [Form.Holds,exampleMap]
    linear_combination (w^66-w^10)*hh
  have h9 : (exampleMap w).Holds (w^36) (w^48) := by
    simp only [Form.Holds,exampleMap]
    linear_combination (w^74-w^44+w^40-w^10)*hh
  have h10 : (exampleMap w).Holds (w^42) (w^52) := by
    simp only [Form.Holds,exampleMap]
    linear_combination (w^84-w^54+w^44-w^34+w^30+w^24-w^20-w^14+w^4-1)*hh + (-w^8+w^6-w^2+1)*hp
  have h11 : (exampleMap w).Holds (w^46) (w^54) := by
    simp only [Form.Holds,exampleMap]
    linear_combination (w^90-w^60+w^46-w^38-w^36+w^34+w^32+w^30-w^24-w^16+w^8+w^6-w^4-w^2-1)*hh + (w^8-w^6+w^4+1)*hp
  have h12 : (exampleMap w).Holds (w^23) (w^27) := by
    simp only [Form.Holds,exampleMap]
    linear_combination (w^40+w^19-w^15-w^13-w^10+w^7+w^5-w)*hh + (-w^3+w)*hp
  have h13 : (exampleMap w).Holds (w^53) (w^57) := by
    simp only [Form.Holds,exampleMap]
    linear_combination (w^100-w^70+w^49-w^45-w^43+w^40+w^37+w^35-w^31-w^19+w^15+w^13-w^10-w^7-w^5+w)*hh + (w^3-w)*hp
  simp only [table,panel,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h12
  · exact h13
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11

theorem distinct (hw : IsPrimitiveRoot w 60) :
    Set.InjOn (left w) ↑table ∧ Set.InjOn (right w) ↑table := by
  have h₁ : ∀ i∈table, i.1<60 ∧ i.2<60 := by decide
  have h₂ : ∀ i∈table, ∀ j∈table, i.1=j.1 ∨ i.2=j.2 → i=j := by decide
  exact ⟨fun i hi j hj e => h₂ i hi j hj (Or.inl (hw.pow_inj (h₁ i hi).1 (h₁ j hj).1 e)),
    fun i hi j hj e => h₂ i hi j hj (Or.inr (hw.pow_inj (h₁ i hi).2 (h₁ j hj).2 e))⟩

theorem proper (hw : IsPrimitiveRoot w 60) : (exampleMap w).Proper := by
  apply Form.proper_of_many (k:=1) (by decide) (by decide : 2*1<table.card)
    (distinct hw).1 (distinct hw).2 (Or.inl (show (exampleMap w).a≠0 from
      pow_ne_zero _ (hw.ne_zero (by decide))))
  intro i hi
  rw [pow_one,pow_one]
  exact holds hw i hi

theorem mixed (hw : IsPrimitiveRoot w 60) : (exampleMap w).Mixed := by
  refine ⟨Or.inl (pow_ne_zero _ (hw.ne_zero (by decide))),?_⟩
  by_contra! he
  simp only [exampleMap] at he
  have hn : w^10=w^20 := by linear_combination he.1 - he.2
  exact (by decide : (10:ℕ)≠20) (hw.pow_inj (by decide) (by decide) hn)

theorem root (hw : IsPrimitiveRoot w 60) (n : ℕ) : w^n∈roots 60 := by
  rw [mem_roots (by decide),←pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow]

theorem full (hw : IsPrimitiveRoot w 60) :
    torsion (exampleMap w) = ↑(table.image (left w)) := by
  apply realization (by decide : 0<60) _ _ (proper hw) (mixed hw)
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact ⟨right w i,root hw _,holds hw i hi⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact root hw _
  rw [card_image_of_injOn (distinct hw).1]
  decide

end TwelvePanel
end Fu

end Directions.BandGap.Lift
