module

public import Addenda.Configurations.PeriodRangeDimension

/-!
# A labelling-independent formulation of attainable dimension and period
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PeriodRange

open scoped Classical
open AngleGrid AngleRay AngleSieve AngleFlat Matrix
variable {n m r q d h N J K L : ℕ} {S T : Finset ℕ} {ι κ : Type}
  {a i j k l : ι} {b : κ} {f g y : ι → ℝ} {w : κ → ℝ} {e : ι ≃ κ}
  {c : ℝ} {t : ℤ}

def attained (n q d : ℕ) :=
  ∃ f : Fin (n+1) → ℝ,AngleGrid.normalized 0 f ∧ Function.Injective f ∧
    degrees f=q ∧ period 0 f=d

theorem attain [Fintype ι] (hc : Fintype.card ι=n+1) (hf : AngleGrid.normalized a f)
    (hi : Function.Injective f) (hq : dim a f=q) (hd : period a f=d) : attained n q d := by
  obtain ⟨r,hr,e,h⟩ := AngleFlat.numbered a f
  have he : r=n := by omega
  subst r
  exact ⟨_,normal_up hf h.1,hi.comp e.symm.injective,
    (dim_eq _).symm.trans ((reindex_dim _ e h.1).symm.trans hq),(same_period h).symm.trans hd⟩

theorem rigid_size {x : Fin (n+1) → ℝ} (hf : AngleGrid.normalized 0 x)
    (hi : Function.Injective x) (hq : degrees x=0) : n+1≤period 0 x := by
  have hh : ¬mobile 0 x := fun h => by have := mobile_degrees hf h;omega
  obtain ⟨v,hv⟩ := rigid_grid hf hh
  have ha := Turn.SmallOrders.numbered hf hi hv (Fintype.card_fin _)
  obtain ⟨hs,hc,_⟩ := Turn.SmallOrders.mem_indices.mp ha
  simpa only [card_range,hc] using card_le_card hs

theorem attained.bounds (h : attained n q d) :
    q≤n ∧ 0<d ∧ d≤2^(n-q) ∧ (q=0 → n+1≤d) := by
  obtain ⟨x,hf,hi,rfl,rfl⟩ := h
  have ht := degrees_rank x
  refine ⟨by omega,period_pos ..,?_,fun h => rigid_size hf hi h⟩
  rw [show n-degrees x=AngleFlat.rank (normals x) by omega]
  exact period_power hf.1

end PeriodRange

end Directions
