/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeList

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

/-- The threshold is independent of the point coordinates. -/
theorem uniform_upper (hd : 0<d) (b : ℕ) {a : ℝ} (ha : cost d (d-1)<a) :
    ∀ᶠ k : ℕ in atTop, ∀ {T : Finset Point} {p z : Point},
      Base T p z → T.card=d+1 → ∀ W : Finset ℂ, W.card≤b →
      ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧ value d k (excess A T)<a := by
  let ε := (a-cost d (d-1))/3
  have he : 0<ε := by unfold ε;linarith
  filter_upwards [Wulff.uniform hd (d-1) (d+1) b he,add_overhead d (d+1) ((d+1)^2) he,
    loglog_top.eventually (eventually_gt_atTop 0)] with k hk hh hl T p z h hc W hw
  obtain ⟨Q,hq⟩ := axis_list h hc
  obtain ⟨v,hv⟩ := shifts h hc
  have hs : ∀ g∈family T p z, g.2=0 ∨ ∃ j, g.2=v j := by
    intro g hg
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hg
    exact hv w hw
  obtain ⟨B,hB,hk',hb⟩ := hk Q (family T p z) (W.image (coord p z)) v hq hs
    (card_image_le.trans hc.le) (card_image_le.trans hw)
  obtain ⟨A,hW,hA,ht⟩ := h.decode hB
  have h₁ := crude T p z B
  rw [hc,hk'] at h₁
  rw [hc] at ht
  refine ⟨A,hW,hA.trans hk',lt_of_le_of_lt (value_mono hl ht d) ?_⟩
  refine lt_of_lt_of_le (hh _ h₁) ?_
  change value d k (leakage T p z B) ≤ cost d (d-1)+ε at hb
  unfold ε at he hb ⊢
  linarith only [hb,he]

theorem upper_min (hd : 0<d) {a : ℝ} (ha : cost d (d-1)<a) :
    ∀ᶠ k : ℕ in atTop, ∀ {T : Finset Point} {p z : Point},
      Base T p z → T.card=d+1 → ∀ mark : Bool, value d k (leastExcess T k mark)<a := by
  filter_upwards [uniform_upper hd 2 ha,loglog_top.eventually (eventually_gt_atTop 0)]
    with k hu hl T p z h hc mark
  obtain ⟨A,hA,hk,hh⟩ := hu h hc {0,1} (by simp)
  exact (value_mono hl (minimum_le hk (hA (by simp)) (hA (by simp)) T mark) d).trans_lt hh


end Free

end Levels

end ComplexGap

end Directions.Critical
