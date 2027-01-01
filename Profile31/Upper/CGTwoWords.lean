/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Algebraic.CGAlgWords

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Uniform finite support and word length for a two-height template. -/

namespace ComplexGap

namespace Two

open Algebraic

variable {q x : ℂ} {d C : ℕ} {S : Finset Chart} {P : Finset ℂ}

def letters (q : ℂ) (v : Fin d → ℂ) : Set ℂ :=
  {x | ∃ i : Fin d, ∃ j : ℕ, x=q^j*v i}

structure Data (S : Finset Chart) (q : ℂ) (v : Fin d → ℂ) where
  P : Finset ℂ
  C : ℕ
  hc : 2≤C
  letter : ∀ p∈P, ∃ i : Fin d, ∃ j<C, p=q^j*v i
  words : ∀ z∈S, Word P z.2 C

theorem bound_letters (v : Fin d → ℂ) (hp : (↑P : Set ℂ) ⊆ letters q v) :
    ∃ c : ℕ, ∀ p∈P, ∃ i : Fin d, ∃ j<c, p=q^j*v i := by
  induction P using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert p P _ ih =>
    obtain ⟨i,j,he⟩ := hp (mem_insert_self p P)
    obtain ⟨c,hc⟩ := ih (fun _ hx => hp (mem_insert_of_mem hx))
    refine ⟨c+j+1,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact ⟨i,j,by omega,he⟩
    obtain ⟨a,b,hb,e⟩ := hc y hy
    exact ⟨a,b,by omega,e⟩

theorem data (v : Fin d → ℂ) (ht : ∀ z∈S,z.2∈Submodule.span ℤ (letters q v)) :
    Nonempty (Data S q v) := by
  have hs : ∀ z : S, ∃ P : Finset ℂ, (↑P : Set ℂ) ⊆ letters q v ∧
      z.val.2∈Submodule.span ℤ (↑P : Set ℂ) :=
    fun z => Submodule.mem_span_finite_of_mem_span (ht _ z.property)
  choose B hB hm using hs
  let P := S.attach.biUnion B
  have hp : (↑P : Set ℂ) ⊆ letters q v := by
    intro y hy
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp (show y∈P from hy)
    exact hB z hz
  have hw : ∀ y∈S.image Prod.snd, ∃ m, Word P y m := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    let u : S := ⟨z,hz⟩
    have hu : ∀ p∈B u, p*1∈P := by
      intro p h
      rw [mul_one]
      exact mem_biUnion.mpr ⟨u,mem_attach _ _,h⟩
    simpa only [mul_one] using Word.of_span_mul (hm u) hu
  obtain ⟨m,_,hW⟩ := Word.uniform hw
  obtain ⟨c,hc⟩ := bound_letters v hp
  refine ⟨⟨P,c+m+2,by omega,?_,?_⟩⟩
  · intro p hp
    obtain ⟨i,j,hj,he⟩ := hc p hp
    exact ⟨i,j,by omega,he⟩
  intro z hz
  exact (hW _ (mem_image_of_mem _ hz)).weaken (by omega)

theorem scale_word (h : Word P x C) (a : ℂ) : Word (P.image (a*·)) (a*x) C := by
  induction h with
  | atom hx => exact Word.atom (mem_image_of_mem _ hx)
  | zero => rw [mul_zero];exact Word.zero
  | add _ _ ih jl => rw [mul_add];exact ih.add jl
  | neg _ ih => rw [mul_neg];exact ih.neg
  | weaken _ hl ih => exact ih.weaken hl

end Two

end ComplexGap

end Directions.Critical
