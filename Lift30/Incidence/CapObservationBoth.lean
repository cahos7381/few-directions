/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapObservationTrace

/-!
# Many observers and many triangle vertices on the same conic
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Corners Grid Views Views.Spread Dilations Observers

namespace CapSample

variable {P O : Finset ℂ} {I : Finset ℕ} {T : ℕ → Tri} {V : ℕ → Finset ℂ}
    {B C r c i j : ℕ} {x y : ℂ}
variable {X Y : Finset ℂ}

theorem factor_le : 2*C ≤ factor C :=
  Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 5 ≠ 0) _)

theorem factor_pos (hC : 2 ≤ C) : 0 < factor C :=
  lt_of_lt_of_le (by omega) (factor_le (C:=C))

theorem second_le (hC : 2 ≤ C) : C ≤ second C :=
  (show C ≤ 2*C by omega).trans (Nat.le_mul_of_pos_right _ (factor_pos hC))

def avoid (I : Finset ℕ) (T : ℕ → Tri) (X : Finset ℂ) :=
  I.filter fun i => (T i).a ∉ X

theorem avoid_dense (h : CapSample P O I T V B)
    (hy : ∀ i ∈ I, (T i).a ∈ Y) (hn : 2*C*(Y ∩ X).card < r)
    (hx : r ≤ C*(I.filter fun i => x ∈ V i).card) :
    r ≤ 2*C*((avoid I T X).filter fun i => x ∈ V i).card := by
  let J := I.filter fun i => (T i).a ∈ X
  have hj : J.card ≤ (Y ∩ X).card := by
    refine card_le_card_of_injOn _ ?_ (h.start.mono (coe_subset.mpr (filter_subset ..)))
    intro i hi
    exact mem_inter.mpr ⟨hy _ (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have hu : I.filter (fun i => x ∈ V i) ⊆ J ∪ ((avoid I T X).filter fun i => x ∈ V i) := by
    intro i hi
    obtain ⟨hi',hv⟩ := mem_filter.mp hi
    by_cases hb : (T i).a ∈ X
    · exact mem_union_left _ (mem_filter.mpr ⟨hi',hb⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hi',hb⟩,hv⟩)
  have hs := (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_right hj _))
  linarith only [hx,hn,Nat.mul_le_mul_left C hs]

/-- Reapply the observation estimate after discarding all rows starting on
the provisional trace. Five common observers force the new row to start on it too. -/
theorem trace_vertices (h : CapSample P O I T V B) (hC : 2 ≤ C)
    (hr : traceThreshold B C ≤ r) (hn : P.card ≤ C*r)
    (hi : I.card ≤ C*r) (hk : (observations I T V).card ≤ C*r)
    (hy : ∀ i ∈ I, (T i).a ∈ Y)
    (hd : ∀ x ∈ O, r ≤ C*(I.filter fun i => x ∈ V i).card)
    (hx : Full P X) (hg : General X) (he : r ≤ factor C*(O ∩ X).card) :
    r ≤ 2*C*(Y ∩ X).card := by
  by_contra! hm
  let J := avoid I T X
  have hj : J ⊆ I := filter_subset ..
  let U := O ∩ X
  have hu (x) (hu : x ∈ U) : r ≤ 2*C*(J.filter fun i => x ∈ V i).card :=
    h.avoid_dense hy hm (hd x (mem_inter.mp hu).1)
  let W := fun i => V i ∩ U
  have hw : r^2 ≤ second C*Spread.mass J W := by
    have hh : r*U.card ≤ 2*C*Spread.mass J W := mass_lower U J V hu
    change r ≤ factor C*U.card at he
    unfold second
    linarith only [Nat.mul_le_mul_left r he,Nat.mul_le_mul_left (factor C) hh]
  have hs := h.restrict hj U
  have hf := Nat.mul_le_mul_right r (second_le hC)
  obtain ⟨i,h₁,j,h₂,h₃,h₄⟩ := hs.rich_pair (C:=second C) (r:=r)
    (by unfold traceThreshold at hr;omega) (hn.trans hf)
    ((card_le_card hj).trans (hi.trans hf)) hw
    ((card_le_card (fewer hj U)).trans (hk.trans hf))
  have h₅ : 5 ≤ (shared T W i j).card := by
    by_contra! h₅
    have ho := h₄.trans (Nat.mul_le_mul_left _ h₅.le)
    change r ≤ factor (second C)*5 at ho
    unfold traceThreshold at hr
    omega
  exact (mem_filter.mp h₁).2 (hs.enters h₁ h₂ h₃ h₅ hx hg inter_subset_right)

theorem both (h : CapSample P O I T V B) (hC : 2 ≤ C)
    (hr : traceThreshold B C ≤ r) (hn : P.card ≤ C*r)
    (hi : I.card ≤ C*r) (hk : (observations I T V).card ≤ C*r)
    (ho : O ⊆ P) (ha : O.card = r) (hy : ∀ i ∈ I, (T i).a ∈ Y)
    (hd : ∀ x ∈ O, r ≤ C*(I.filter fun i => x ∈ V i).card) :
    ∃ X, Full P X ∧ General X ∧ r ≤ factor C*(O ∩ X).card ∧ r ≤ 2*C*(Y ∩ X).card := by
  obtain ⟨X,hx,hg,he⟩ := h.large_trace hr hn hi (h.first_mass ha hd) hk ho
  exact ⟨X,hx,hg,he,h.trace_vertices hC hr hn hi hk hy hd hx hg he⟩

end CapSample

end Directions.BandGap.Lift

