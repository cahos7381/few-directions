module

public import Directions.Reduction.Trace27ClosedRanks

/-!
# The finite local rectangle estimate in centered Cartesian coordinates
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace SampleScreen

open Wiring Wiring.Sectors
open scoped Classical

variable {s w : ℝ} {P W A B : Finset ℂ} {x y o : ℂ} {D q L h N : ℕ}

def axis (o p : ℂ) := (p.re-o.re,p.im-o.im)

theorem axis_continuous (o : ℂ) : Continuous (axis o) := by unfold axis; fun_prop

def internal (A : Finset ℂ) (o : ℂ) (s w : ℝ) :=
  (A ×ˢ A).filter fun e => (axis o e.1,axis o e.2) ∈ stripDirections s w

def crossing (A B : Finset ℂ) (o : ℂ) (s w : ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, (axis o x,axis o y) ∈ stripDirections s w

def earlier (A B : Finset ℂ) := ∀ x ∈ A, ∀ y ∈ B, x.re < y.re

theorem strip_iff (hxy : x.re < y.re) (o : ℂ) (s w : ℝ) :
    (axis o x,axis o y) ∈ stripDirections s w ↔ slope x y ∈ Set.Icc (s-w) (s+w) := by
  change |intercept s (axis o x)-intercept s (axis o y)| ≤
    w * |(axis o x).1-(axis o y).1| ↔ _
  rw [abs_sub_comm,abs_sub_comm (axis o x).1,slope_eq hxy]
  simp only [intercept,axis,sub_sub_sub_cancel_right]
  rw [abs_of_pos (sub_pos.mpr hxy),abs_le,Set.mem_Icc,le_div_iff₀ (sub_pos.mpr hxy),
    div_le_iff₀ (sub_pos.mpr hxy)]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem scene_le (W A : Finset ℂ) (o : ℂ) (s w : ℝ) :
    (scene W (Grid.rank (slopeSet W) (s-w)) (last (slopeSet W) (s+w)) A A).card ≤
      (internal A o s w).card := by
  apply Finset.card_le_card
  intro e he
  obtain ⟨he,hx,hy⟩ := Finset.mem_filter.mp he
  obtain ⟨hx',hy',hm⟩ := mem_active.mp he
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,
    (strip_iff hm.1 _ _ _).mpr ((meeting_closed hx' hy' hm.1 s w).mp hm)⟩

structure GeneralSample (P : Finset ℂ) (N : ℕ) : Prop where
  regular : Regular P
  size : N ≤ P.card
  few : (lines P).card ≤ 2*P.card
  thin : ¬Chief P 2

def OrderedEstimate (D q L h N : ℕ) : Prop :=
  ∀ (P W A B : Finset ℂ) (o : ℂ) (s w : ℝ), GeneralSample P N → W ⊆ P →
    P.card ≤ h*W.card → A ⊆ W → B ⊆ W → 0 < w → earlier A B →
    (closedLabels P s w).card ≤ D*W.card → crossing A B o s w →
    q*(A.card*B.card) < W.card^2 + q*L*((internal A o s w).card+W.card)

theorem ordered_estimate (D q : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ h : ℕ, 0 < h → ∃ N : ℕ, OrderedEstimate D q L h N := by
  obtain ⟨L,hl,hL⟩ := local_unconditional D q
  refine ⟨L,hl,?_⟩
  intro h hh
  obtain ⟨N,hN⟩ := hL h hh
  refine ⟨N,?_⟩
  intro P W A B o s w hg hw hs ha hb hw' he hd hc
  have hij := Finset.card_le_card (lower_subset (slopeSet W) (show s-w ≤ s+w by linarith))
  have hd' := (closed_size hw s hw').trans hd
  have ht := hN P W A B _ _ hg.regular hg.size hg.few hg.thin hw hs ha hb hij hd' (by
    intro x hx y hy
    have hxy := he x hx y hy
    exact (meeting_closed (ha hx) (hb hy) hxy s w).mpr
      ((strip_iff hxy o s w).mp (hc _ hx _ hy)))
  exact ht.trans_le (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (scene_le W A o s w) _)))

end SampleScreen

end Trace
end Directions
