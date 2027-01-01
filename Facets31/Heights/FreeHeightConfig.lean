/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeHeightSlots

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

open Label

namespace Heights

/-! Height and rank parameters. The multiplier list may be prescribed. -/

variable {d r n : ℕ} {q : Fin d → ℂ}

structure Positive (q : Fin d → ℂ) : Prop where
  independent : AlgebraicIndependent ℚ q
  real_q : ∀ i, (q i).im=0
  pos_q : ∀ i, 0<(q i).re

def ordinate (q : Fin d → ℂ) : Option (Fin d) → ℂ
  | none => 1
  | some i => (q i)⁻¹

theorem Positive.one_ne (h : Positive q) (i : Fin d) : q i≠1 :=
  (Fibres.trans_infinite (h.independent.transcendental i)).ne_one

theorem Positive.nonzero (h : Positive q) (i : Fin d) : q i≠0 :=
  (h.independent.transcendental i).ne_zero

theorem Positive.injective (h : Positive q) : Function.Injective (ordinate q) := by
  rintro (_|i) (_|j) he
  · rfl
  · exact (h.one_ne _ (inv_eq_one.mp he.symm)).elim
  · exact (h.one_ne _ (inv_eq_one.mp he)).elim
  exact congrArg some (h.independent.injective (inv_injective he))

theorem ordinate_mem (q : Fin d → ℂ) (l : Option (Fin d)) : ordinate q l∈field q := by
  cases l with
  | none => exact one_mem _
  | some i => exact inv_mem (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))

theorem Positive.real (h : Positive q) (l : Option (Fin d)) : (ordinate q l).im=0 := by
  cases l <;> simp [ordinate,Complex.inv_im,h.real_q]

theorem Positive.pos (h : Positive q) (l : Option (Fin d)) : 0<(ordinate q l).re := by
  cases l with
  | none => simp [ordinate]
  | some i =>
    rw [ordinate,Complex.inv_re]
    exact div_pos (h.pos_q i) (Complex.normSq_pos.mpr (h.nonzero i))

theorem Positive.nz (h : Positive q) (l : Option (Fin d)) : ordinate q l≠0 := by
  intro he
  have hp := h.pos l
  rw [he,Complex.zero_re] at hp
  exact lt_irrefl _ hp

structure Config (q : Fin d → ℂ) (n r : ℕ) where
  positive : Positive q
  base : Fin d
  v : Fin r → ℂ
  linear : LinearIndependent (field q) v
  real_v : ∀ j, (v j).im=0
  pick : Fin n → Fin r
  onto : Function.Surjective pick
  level : Fin n → Option (Fin d)
  covers : ∀ i, i=base ∨ ∃ j, level j=some i

theorem config (hd : 0<d) (hq : Positive q) (m : Option (Fin d) → ℕ)
    (hm : ∀ l, 0<m l) (hn : ∑ l, m l=n+2) (hr : 0<r) (hs : r≤n) :
    ∃ P : Config q n r,
      ∀ l, (univ.filter fun i => P.level i=l).card+reserve P.base l=m l := by
  let a : Fin d := ⟨0,hd⟩
  obtain ⟨v,hv,hv'⟩ := real_vectors q r
  obtain ⟨f,hf⟩ := selector hr hs
  obtain ⟨g,hg,hg'⟩ := slots a m hm hn
  exact ⟨⟨hq,a,v,hv,hv',f,hf,g,hg⟩,hg'⟩

end Heights

end Directions.Critical.ComplexGap.Levels.Free
