/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeProfile
public import Facets31.Orders.ExampleIndependent

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

/-! Positive real parameters giving any prescribed transverse rank.
A selector uses every one of the r independent increments away from
the distinguished base index. -/

open Label

structure Parameters (d r : ℕ) where
  q : Fin d → ℂ
  v : Fin r → ℂ
  base : Fin d
  pick : Fin d → Fin r
  covers : ∀ j, ∃ i, i≠base ∧ pick i=j
  independent : AlgebraicIndependent ℚ q
  linear : LinearIndependent (field q) v
  real_q : ∀ i, (q i).im=0
  pos_q : ∀ i, 0<(q i).re
  real_v : ∀ j, (v j).im=0

theorem parameters {d r : ℕ} (hr : 0<r) (hd : r<d) : Nonempty (Parameters d r) := by
  obtain ⟨f,hf,hf₀,hf₁⟩ := Examples.independent (r+d)
  let u := f ∘ (finSumFinEquiv : Fin r ⊕ Fin d ≃ Fin (r+d))
  let q : Fin d → ℂ := u ∘ Sum.inr
  let v : Fin r → ℂ := u ∘ Sum.inl
  have hu : AlgebraicIndependent ℚ (Sum.elim v q) := by
    have he : Sum.elim v q=u := by funext i;cases i <;> rfl
    rw [he]
    exact hf.comp _ finSumFinEquiv.injective
  obtain ⟨hq,hv⟩ := AlgebraicIndependent.sumElim_iff.mp hu
  have hv' : AlgebraicIndependent (field q) v :=
    IntermediateField.algebraicIndependent_adjoin_iff.mpr hv
  let a : Fin d := ⟨0,by omega⟩
  let pick (i : Fin d) : Fin r := if h : i.val-1<r then ⟨i.val-1,h⟩ else ⟨0,hr⟩
  refine ⟨⟨q,v,a,pick,?_,hq,hv'.linearIndependent,fun _ => hf₀ _,fun _ => hf₁ _,
    fun _ => hf₀ _⟩⟩
  intro j
  refine ⟨⟨j.val+1,by omega⟩,?_,?_⟩
  · simp [a]
  simp [pick]

namespace Parameters

variable {d r : ℕ} (P : Parameters d r)

include P in
theorem positive : 0<d := Nat.zero_lt_of_lt P.base.isLt

theorem one_ne (i : Fin d) : P.q i≠1 :=
  (Fibres.trans_infinite (P.independent.transcendental i)).ne_one

theorem nonzero (i : Fin d) : P.q i≠0 := (P.independent.transcendental i).ne_zero

theorem q_mem (i : Fin d) : P.q i∈field P.q :=
  IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)

def height (i : Fin d) := (P.q i)⁻¹

theorem height_mem (i : Fin d) : P.height i∈field P.q := inv_mem (P.q_mem i)

theorem height_ne (i : Fin d) : P.height i≠1 := fun h => P.one_ne i (inv_eq_one.mp h)

theorem height_inj : Function.Injective P.height :=
  fun _ _ h => P.independent.injective (inv_injective h)

theorem height_nz (i : Fin d) : P.height i≠0 := inv_ne_zero (P.nonzero i)

theorem height_real (i : Fin d) : (P.height i).im=0 := by
  simp [height,Complex.inv_im,P.real_q]

theorem height_pos (i : Fin d) : 0<(P.height i).re := by
  rw [height,Complex.inv_re]
  exact div_pos (P.pos_q i) (Complex.normSq_pos.mpr (P.nonzero i))

end Parameters

end Directions.Critical.ComplexGap.Levels.Free
