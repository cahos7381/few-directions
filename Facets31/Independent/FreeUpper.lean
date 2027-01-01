/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeError
public import Facets31.Independent.FreeClear
public import Facets31.CGWulff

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

theorem generators (T : Finset Point) (p z : Point) (q : Fin d → ℂ) :
    ∃ v : Fin (rank T p z q) → ℂ, ∀ g∈family T p z, g.2 ∈ lattice q v := by
  obtain ⟨v,_,hv,_⟩ := selection T p z q
  have hm : ∀ x∈samples T p z, x∈Submodule.span (field q) (Set.range v) :=
    fun x hx => by rw [hv];exact Submodule.subset_span hx
  obtain ⟨u,hu⟩ := lattice_cover hm
  refine ⟨u,?_⟩
  intro g hg
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hg
  exact hu _ (mem_image_of_mem (twist p z) hw)

theorem crude (T : Finset Point) (p z : Point) (A : Finset ℂ) :
    leakage T p z A ≤ T.card*A.card := by
  apply (card_le_card sdiff_subset).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum fun g _ => card_image_le).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ card_image_le

theorem Full.upper (h : Full T p z q) (hn : ¬Flat T) {a : ℝ}
    (ha : cost d (rank T p z q)<a) (W : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧ value d k (excess A T)<a := by
  let ε := (a-cost d (rank T p z q))/2
  have he : 0<ε := by unfold ε; linarith
  obtain ⟨v,hv⟩ := generators T p z q
  have hs : ∀ g∈family T p z, g.1=1 ∨ ∃ i,g.1=q i := by
    intro g hg
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hg
    exact h.supported w hw
  have hu := wulff_upper h.pos (h.positive hn) (base_ne h.independent) v hs hv he
    (W.image (coord p z))
  filter_upwards [hu,add_overhead d T.card (T.card^2) he,
    loglog_top.eventually (eventually_gt_atTop 0)] with k hk hh hl
  obtain ⟨B,hB,hk',hb⟩ := hk
  obtain ⟨A,hw,hA,ht⟩ := h.decode hB
  refine ⟨A,hw,hA.trans hk',lt_of_le_of_lt (value_mono hl ht d) ?_⟩
  refine lt_of_lt_of_le (hh _ (hk' ▸ crude T p z B)) ?_
  change value d k (leakage T p z B) ≤ cost d (rank T p z q)+ε at hb
  unfold ε at hb ⊢
  linarith only [hb]


end Free

end Levels

end ComplexGap

end Directions.Critical
