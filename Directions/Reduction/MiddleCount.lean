module

public import Directions.Reduction.MiddleDrop

/-!
# Changes of the two lower halves after deletion
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Median

open scoped Classical
open Wiring Ungar
variable {P Q A B V : Finset ℂ} {x y z p q a b c : ℂ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

def ind (p : Prop) : ℕ := if p then 1 else 0

theorem promote_inter (ha : a∉A) (p : ℂ) (B : Finset ℂ) :
    (promote A a p ∩ B).card = (A.erase p ∩ B).card + ind (p∈A ∧ a∈B) := by
  by_cases hp : p∈A
  · have he : a ∉ A.erase p ∩ B := fun h => ha (mem_of_mem_erase (mem_inter.mp h).1)
    by_cases h : a∈B
    · have hu : promote A a p ∩ B = insert a (A.erase p ∩ B) := by
        ext x
        by_cases hn : x=a <;> simp [promote,hp,h,hn]
      rw [hu,card_insert_of_notMem he]
      simp [ind,hp,h]
    have hu : promote A a p ∩ B = A.erase p ∩ B := by
      ext x
      by_cases he : x=a <;> simp [promote,hp,h,he]
    simp [hu,ind,hp,h]
  simp [promote,ind,hp]

theorem promote_inter_both (ha : a∉A) (hb : b∉B) (p : ℂ) :
    (promote A a p ∩ promote B b p).card + ind (p∈A ∧ p∈B) =
    (A∩B).card + ind (p∈A ∧ a∈B) + ind (p∈B ∧ b∈A) +
      ind (p∈A ∧ p∈B ∧ a=b) := by
  rw [promote_inter ha,inter_comm (A.erase p),promote_inter hb,
    show B.erase p ∩ A.erase p = (A∩B).erase p by ext;simp only [mem_erase,mem_inter];tauto]
  have hu : ((A∩B).erase p).card + ind (p∈A ∧ p∈B) = (A∩B).card := by
    by_cases h : p∈A ∩ B
    · simpa [ind,mem_inter.mp h] using card_erase_add_one h
    simp [ind,mt mem_inter.mpr h]
  have h₁ : (p∈B ∧ b∈A.erase p) ↔ (p∈B ∧ b∈A) := by
    simp only [mem_erase]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun e => hb (e.symm ▸ h.1),h.2⟩⟩
  have h₂ : ind (p∈A ∧ a∈promote B b p) =
      ind (p∈A ∧ a∈B) + ind (p∈A ∧ p∈B ∧ a=b) := by
    by_cases hp : p∈A
    · have h : a≠p := fun e => ha (e.symm ▸ hp)
      by_cases he : a=b
      · simp [ind,promote_mem,he,hb,hp]
      simp [ind,promote_mem,hp,he,h]
    simp [ind,hp]
  rw [h₁,h₂]
  omega

end Median

end Directions
