module

public import Addenda.Incidence.SextGeneral

/-!
# Eight directions suffice for the square and its inner antipodal pair
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sext

open scoped Classical
variable {P Q : Finset ℂ} {x y z : ℂ} {t : ℝ}

def basis : Finset ℂ := {⟨2,0⟩,⟨0,2⟩,⟨2,2⟩,⟨2,-2⟩}

theorem basis_card : basis.card=4 := by
  unfold basis
  repeat rw [card_insert_of_notMem (by norm_num [Complex.ext_iff])]
  simp

theorem reflect (hx : x∈sq) : -x∈sq := by
  simp only [sq,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> norm_num [sq,Complex.ext_iff]

theorem chord (hx : x∈sq) (hy : y∈sq) (hn : x≠y) : code (x-y)∈basis.image code := by
  have hv : x-y∈basis ∨ y-x∈basis := by
    simp only [sq,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> try contradiction
    all_goals norm_num [basis,Complex.ext_iff]
  rcases hv with h|h
  · exact mem_image_of_mem _ h
  rw [code_sub_swap]
  exact mem_image_of_mem _ h

theorem center (ht : t≠0) : code ((t:ℂ)-(-(t:ℂ)))∈basis.image code := by
  have hv : (t:ℂ)-(-(t:ℂ))=t • (⟨2,0⟩ : ℂ) := by
    apply Complex.ext <;> simp
    ring
  rw [hv,code_smul _ ht]
  exact mem_image_of_mem _ (by simp [basis])

theorem at_most_eight (ht : 0<t) : (lines (family t)).card≤8 := by
  let A := basis.image code
  let B := sq.image fun p => code ((t:ℂ)-p)
  have h₁ (p) (hp : p∈sq) : code ((t:ℂ)-p)∈A ∪ B :=
    mem_union_right _ (mem_image_of_mem _ hp)
  have h₂ (p) (hp : p∈sq) : code (-(t:ℂ)-p)∈A ∪ B := by
    rw [←code_neg,show -(-(t:ℂ)-p)=(t:ℂ)- -p by ring]
    exact h₁ _ (reflect hp)
  have hs : codes (family t) ⊆ A ∪ B := by
    intro d hd
    obtain ⟨p,hp,q,hq,hne,rfl⟩ := mem_codes.mp hd
    simp only [family,mem_insert] at hp hq
    rcases hp with rfl|rfl|hp <;> rcases hq with rfl|rfl|hq <;> try contradiction
    · exact mem_union_left _ (center ht.ne')
    · exact h₁ q hq
    · rw [code_sub_swap]
      exact mem_union_left _ (center ht.ne')
    · exact h₂ q hq
    · rw [code_sub_swap]
      exact h₁ p hp
    · rw [code_sub_swap]
      exact h₂ p hp
    exact mem_union_left _ (chord hp hq hne)
  rw [card_lines]
  have hA : A.card≤4 := card_image_le.trans_eq basis_card
  have hB : B.card≤4 := card_image_le.trans_eq sq_card
  exact (card_le_card hs).trans ((card_union_le ..).trans (by omega))

end Sext

end Directions
