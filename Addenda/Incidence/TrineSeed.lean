module

public import Addenda.Incidence.TrineSidon

/-!
# Signed four-sets indexed by an ordering of the three roots
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine

open Atoms Frequency Tangencies Generic
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' : ℂ}

open Triple

structure Ordered (h : ℕ) (Y : Finset ℂ) (x y z : ℂ) : Prop extends TripleSet h Y where
  first : x ∈ Y
  second : y ∈ Y
  third : z ∈ Y
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

def seed (x y z : ℂ) : Finset ℂ := {x*y,y*y,-(x*z),-(z*z)}

namespace Ordered
variable (F : Ordered h Y x y z)
include F

theorem swap : Ordered h Y x z y :=
  ⟨F.toTripleSet,F.first,F.third,F.second,F.xz,F.xy,F.yz.symm⟩

theorem list : Y = {x,y,z} := by
  have hs : ({x,y,z} : Finset ℂ) ⊆ Y :=
    insert_subset F.first (insert_subset F.second (singleton_subset_iff.mpr F.third))
  exact (eq_of_subset_of_card_le hs (by simp [F.xy,F.xz,F.yz,F.clean.size])).symm

theorem basis : seed x y z ⊆ roots h := by
  have hx := F.sub F.first
  have hy := F.sub F.second
  have hz := F.sub F.third
  exact insert_subset (mul_mem_roots F.pos hx hy) (insert_subset (mul_mem_roots F.pos hy hy)
    (insert_subset (Moving.neg_root F.pos F.ev (mul_mem_roots F.pos hx hz))
      (singleton_subset_iff.mpr (Moving.neg_root F.pos F.ev (mul_mem_roots F.pos hz hz)))))

theorem four : (seed x y z).card=4 := by
  have h₁ : x*y ≠ y*y := fun e => F.xy (mul_right_cancel₀ (F.nz F.second) e)
  have h₂ : x*z ≠ z*z := fun e => F.xz (mul_right_cancel₀ (F.nz F.third) e)
  have ha := F.negated F.first F.second F.first F.third
  have hb := F.negated F.first F.second F.third F.third
  have hc := F.negated F.second F.second F.first F.third
  have hd := F.negated F.second F.second F.third F.third
  simp [seed,h₁,h₂,ha,hb,hc,hd]

theorem tag (ht : t ∈ Y) (he : t*t ∈ seed x y z) : t=y := by
  simp only [seed,mem_insert,mem_singleton] at he
  rcases he with he|he|he|he
  · rcases F.sidon ht ht F.first F.second (congrArg (·^conductor) he) with h|h
    · exact h.2
    exact h.1
  · rcases F.sidon ht ht F.second F.second (congrArg (·^conductor) he) with h|h <;> exact h.1
  · exact (F.negated ht ht F.first F.third he).elim
  exact (F.negated ht ht F.third F.third he).elim

theorem dual (ht : t ∈ Y) (he : -(t*t) ∈ seed x y z) : t=z := by
  apply F.swap.tag ht
  simp only [seed,mem_insert,mem_singleton,neg_inj] at he ⊢
  rcases he with he|he|he|he
  · exact Or.inr (Or.inr (Or.inl (neg_eq_iff_eq_neg.mp he)))
  · exact Or.inr (Or.inr (Or.inr (neg_eq_iff_eq_neg.mp he)))
  · exact Or.inl he
  exact Or.inr (Or.inl he)

end Ordered

end Trine

end Trace

end Directions
