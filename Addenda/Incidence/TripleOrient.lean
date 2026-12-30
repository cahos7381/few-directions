module

public import Addenda.Incidence.TripleBlock

/-!
# One frequency or a vanishing signed transversal
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Triple

open Atoms Frequency

variable {K : ℕ} {i j : Mark} {S T : Finset Mark} {f g : ℂ}

def single (Y : Finset ℂ) (p r : ℂ) (K : ℕ) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, (p*x)^K = (p*y)^K ∧ (p*x)^K = (r/y)^K

def transversal (Y : Finset ℂ) (p r : ℂ) (d : ℂ → ℂ) : Prop :=
  (∀ x ∈ Y, d x = p*x ∨ d x = r/x) ∧ (∑ x ∈ Y, d x) = 0

theorem Block.types (b : Block Y p r h K) (hx : x ∈ Y) (hy : y ∈ Y) :
    ((p*x)^K = (p*y)^K ∧ (r/x)^K = (r/y)^K) ∨
      ((p*x)^K = (r/y)^K ∧ (r/x)^K = (p*y)^K) := by
  have he := b.common hx hy
  unfold label at he
  have ht : (p*x)^K*(r/x)^K = (p*y)^K*(r/y)^K := by
    rw [←mul_pow,←mul_pow]
    congr 1
    have := b.nonzero hx
    have := b.nonzero hy
    field_simp
  have hf : ((p*x)^K - (p*y)^K) * ((p*x)^K - (r/y)^K) = 0 := by
    linear_combination (p*x)^K*he - ht
  rcases mul_eq_zero.mp hf with hf|hf
  · exact Or.inl ⟨sub_eq_zero.mp hf,by linear_combination he-hf⟩
  exact Or.inr ⟨sub_eq_zero.mp hf,by linear_combination he-hf⟩

theorem Block.fibre (b : Block Y p r h K) (t : ℂ) :
    ∑ i ∈ (marks Y).filter (fun i => val p r i ^ K = t), val p r i = 0 := by
  by_contra hn
  obtain ⟨i,hi,j,hj,ht⟩ := b.cross (filter_subset ..) hn
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  exact hj' (mem_filter.mpr ⟨hj,ht.trans (mem_filter.mp hi).2⟩)

theorem Block.dichotomy (b : Block Y p r h K) :
    single Y p r K ∨ ∃ d : ℂ → ℂ, transversal Y p r d := by
  by_cases he : ∀ x ∈ Y, (p*x)^K = (r/x)^K
  · left
    intro x hx y hy
    rcases b.types hx hy with h|h
    · exact ⟨h.1,h.1.trans (he _ hy)⟩
    exact ⟨h.1.trans (he _ hy).symm,h.1⟩
  push Not at he
  obtain ⟨y,hy,hd⟩ := he
  let d := fun x : ℂ => if (p*x)^K = (p*y)^K then p*x else r/x
  refine Or.inr ⟨d,fun x _ => by unfold d;split <;> simp,?_⟩
  have ht := b.fibre ((p*y)^K)
  rw [sum_filter,marks,sum_product] at ht
  rw [←ht]
  apply sum_congr rfl
  intro x hx
  rw [Fintype.sum_bool]
  rcases b.types hx hy with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · simp [d,Atoms.val,mon,h₁,h₂,Ne.symm hd]
  simp [d,Atoms.val,mon,h₁,h₂,Ne.symm hd]

end Triple

end Trace

end Directions
