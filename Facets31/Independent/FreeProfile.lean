/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.LabelMain
public import Profile31.LevelGaps
public import Profile31.TypeMain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Free

open Real Fibres Label IntermediateField
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {d r k : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}

def rank (T : Finset Point) (p z : Point) (q : Fin d → ℂ) :=
  Module.finrank (field q) (Submodule.span (field q) (samples T p z : Set ℂ))

structure Axes (T : Finset Point) (p z : Point) (q : Fin d → ℂ) : Prop extends Base T p z where
  pos : 0<d
  independent : AlgebraicIndependent ℚ q
  realized : ∀ i, ∃ w∈T, p.2/w.2 = q i

structure Full (T : Finset Point) (p z : Point) (q : Fin d → ℂ) : Prop
    extends Axes T p z q where
  supported : ∀ w∈T, p.2/w.2=1 ∨ ∃ i, p.2/w.2=q i

theorem selection (T : Finset Point) (p z : Point) (q : Fin d → ℂ) :
    ∃ v : Fin (rank T p z q) → ℂ, (∀ i, v i∈samples T p z) ∧
      Submodule.span (field q) (Set.range v) =
        Submodule.span (field q) (samples T p z : Set ℂ) ∧
      LinearIndependent (field q) v := by
  have := FiniteDimensional.span_of_finite (field q) (samples T p z).finite_toSet
  exact Submodule.exists_fun_fin_finrank_span_eq _ _

theorem Axes.positive (h : Axes T p z q) (hn : ¬Flat T) :
    0<rank T p z q := by
  have := FiniteDimensional.span_of_finite (field q) (samples T p z).finite_toSet
  obtain ⟨w,hw,he⟩ := h.witness hn
  have hd : twist p z w ≠ 0 := by
    rw [twist,bracket_formula _ _ _ (h.ext _ h.second) (h.ext _ hw)]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (h.ext _ h.first)) he)
      (mul_ne_zero (h.ext _ h.second) (h.ext _ hw))
  apply Nat.pos_of_ne_zero
  rw [rank,Ne,Submodule.finrank_eq_zero,Submodule.span_eq_bot]
  exact fun hh => hd (hh _ (mem_image_of_mem _ hw))

theorem Axes.base (h : Axes T p z q) : A ⊆ Inactive.images A T p := by
  intro x hx
  refine mem_biUnion.mpr ⟨_,mem_image_of_mem (chart p) h.first,
    mem_image.mpr ⟨_,hx,?_⟩⟩
  simp [chart,act,div_self (h.ext _ h.first)]

theorem Axes.target (h : Axes T p z q) (ha : 2≤A.card) :
    (Inactive.images A T p).card ≤ A.card + excess A T := by
  apply le_trans (b:=((directions (scene A T)).erase none).card)
  · apply card_le_card_of_injOn (label p) _ (label_injective (h.ext _ h.first)).injOn
    intro x hx
    obtain ⟨g,hg,hh⟩ := mem_biUnion.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hg
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hh
    exact transversal_mem (h.ext _ h.first) hw (h.ext _ hw) ht
  rw [card_erase_of_mem (horizontal_mem T ha),excess]
  omega


end Free

end Levels

end ComplexGap

end Directions.Critical
