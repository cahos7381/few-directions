/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.LevelGaps
public import Facets31.Cyclic.CGCyclic
public import Profile31.Orders.CGMixedRank

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Strip

/-! Heights in a cyclic progression up to roots of unity. The chosen
anchors give the two endpoints, and V is a finite set of representatives. -/

open IntermediateField Real LocalSize Fibres
variable {A : Finset ℂ} {T : Finset Point} {p z w : Point} {q : ℂ}
variable {V : Finset ℂ}

structure ChartData (T : Finset Point) (p z : Point) (V : Finset ℂ) : Prop
    extends Base T p z where
  contains : 1∈V
  group : ∀ t∈V, t∈heightGroup T
  transition : ∀ w∈T, ∀ t∈V, (p.2/w.2)*t ∈ V∪V.image ((p.2/z.2)*·)

def scaled (T : Finset Point) (p z : Point) (V : Finset ℂ) :=
  ((family T p z) ×ˢ V).image fun y => y.1.2/(y.1.1*y.2)

def rank (T : Finset Point) (p z : Point) (V : Finset ℂ) :=
  Module.finrank ℚ⟮p.2/z.2⟯ (Submodule.span ℚ⟮p.2/z.2⟯ (scaled T p z V : Set ℂ))

theorem scaled_mem {g : Chart} {t : ℂ} (hg : g∈family T p z) (ht : t∈V) :
    g.2/(g.1*t)∈scaled T p z V :=
  mem_image.mpr ⟨(g,t),mem_product.mpr ⟨hg,ht⟩,rfl⟩

theorem ChartData.unit (h : ChartData T p z V) : ∀ t∈V, t≠0 :=
  fun _ ht => MixedRank.nonzero h.ext (h.group _ ht)

theorem ChartData.move (h : ChartData T p z V) :
    ∀ g∈family T p z, ∀ t∈V, g.1*t∈V∪V.image ((p.2/z.2)*·) := by
  intro g hg
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hg
  exact h.transition _ hw

theorem ChartData.positive (h : ChartData T p z V) (hn : ¬Flat T) :
    1≤rank T p z V := by
  obtain ⟨w,hw,ht⟩ := h.witness hn
  have hv : twist p z w≠0 := by
    rw [twist,bracket_formula _ _ _ (h.ext _ h.second) (h.ext _ hw)]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (h.ext _ h.first)) ht)
      (mul_ne_zero (h.ext _ h.second) (h.ext _ hw))
  have := FiniteDimensional.span_of_finite ℚ⟮p.2/z.2⟯ (scaled T p z V).finite_toSet
  apply Nat.pos_of_ne_zero
  unfold rank
  rw [Ne,Submodule.finrank_eq_zero,Submodule.span_eq_bot]
  intro hu
  exact div_ne_zero hv (mul_ne_zero (div_ne_zero (h.ext _ h.first) (h.ext _ hw)) one_ne_zero)
    (hu _ (scaled_mem (mem_image_of_mem (reset p z) hw) h.contains))

end Strip

end Levels

end ComplexGap

end Directions.Critical
