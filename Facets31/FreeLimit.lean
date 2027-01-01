/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeUpper
public import Facets31.StripReal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Free

/-! Exact leading constants when the distinct nontrivial relative
heights are algebraically independent. -/

open Real Fibres Label IntermediateField
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {d r k : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}

theorem Full.limit (h : Full T p z q) (hn : ¬Flat T) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => value d k (leastExcess T k (mark k))) atTop
      (nhds (cost d (rank T p z q))) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 2,uniform_lower h.pos (h.positive hn) ha] with k hk hh
    obtain ⟨A,⟨hA,_⟩,he⟩ := minimum_attained T hk (mark k)
    rw [←he]
    exact hh h.toAxes hn rfl _ hA
  intro a ha
  filter_upwards [h.upper hn ha {0,1},loglog_top.eventually (eventually_gt_atTop 0)] with k hh hl
  obtain ⟨A,hw,ha,hu⟩ := hh
  have hc := minimum_le ha (hw (by simp)) (hw (by simp)) T (mark k)
  exact (value_mono hl hc d).trans_lt hu

theorem Full.intrinsic {p' z' : Point} {q' : Fin d → ℂ}
    (h : Full T p z q) (h' : Full T p' z' q') (hn : ¬Flat T) :
    rank T p z q = rank T p' z' q' := by
  have he := tendsto_nhds_unique (h.limit hn (fun _ => false)) (h'.limit hn (fun _ => false))
  have hd := h.pos
  rw [cost,cost,div_left_inj₀ (by positivity),mul_left_inj' (by positivity)] at he
  exact_mod_cast he

theorem Full.real_limit (h : Full T p z q) (hn : ¬Flat T)
    (ht : RealModel.RealTemplate T) (mark : ℕ → Bool) :
    Tendsto (fun k : ℕ => value d k (RealModel.leastExcess T k (mark k))) atTop
      (nhds (cost d (rank T p z q))) := by
  simp_rw [RealModel.least_eq ht]
  exact h.limit hn mark


end Free

end Levels

end ComplexGap

end Directions.Critical
