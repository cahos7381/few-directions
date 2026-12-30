/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.BudgetTypical

/-!
# Reading selected pairs inside an exchange square
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

open Wiring
open Projection (spot)
variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}

def observed (x : State B) (Q : ℤ → ℂ) (E : Finset (ℂ × ℂ)) (N T : ℕ) :=
  ((system B).exchanges x N T).filter fun p => (Q p.1,Q p.2) ∈ E

theorem Reads.center_of (h : Reads x S w) {a i j : ℤ} (hs : (system B).Swap x a i j) :
    ∀ᶠ n in atTop, center (S n).points ((bead S w n i,bead S w n j),(a,i)) = w n := by
  filter_upwards [h.cut_eq hs,h.valid a,h.flags (0,i)] with n ht hv hi
  have he : (cut S w n i j:ℤ) - Projection.Raw.first (S n).points - a = (w n).1 := by
    rw [ht,col,column_eq hv]
    have := hv.1
    omega
  simp only [center,cut,bead,Sheet.pointAt] at he ⊢
  rw [he,(point_spec (S n).regular ((S n).member _ _ hi)).2,(S n).rank_tag]
  ext <;> simp

theorem Reads.inj_axis (h : Reads x S w) (N : ℕ) :
    ∀ᶠ n in atTop, Set.InjOn (bead S w n) ↑(Tail.axis N) := by
  filter_upwards [(eventually_all_finset (Tail.axis N)).mpr fun i _ => h.flags (0,i)] with n hn
  intro i hi j hj he
  exact ((S n).board.tag_bij (w n)).1 (point_injective (S n).regular
    ((S n).member _ _ (hn _ hi)) ((S n).member _ _ (hn _ hj)) he)

theorem Reads.observed_le (h : Reads x S w) (hd : (system B).Travelling x)
    {N T : ℕ} (hT : T ≤ N) :
    ∀ᶠ n in atTop, ∀ E, (observed x (bead S w n) E N T).card ≤
      (visible (S n).points E N (w n)).card := by
  let F := system B
  let g (n : ℕ) (p : ℤ × ℤ) :=
    ((bead S w n p.1,bead S w n p.2),(F.contact x p.1 p.2,p.1))
  have hr : ∀ᶠ n in atTop, ∀ p ∈ F.exchanges x N T,
      center (S n).points (g n p) = w n := by
    exact (eventually_all_finset _).mpr fun p hp =>
      h.center_of (hd.contacts (mem_filter.mp hp).2.1)
  filter_upwards [hr,h.inj_axis N] with n hn hi E
  refine card_le_card_of_injOn (g n) ?_ ?_
  · intro p hp
    obtain ⟨he,hm⟩ := mem_filter.mp hp
    obtain ⟨ha,_,hc⟩ := mem_filter.mp he
    have h₁ := (mem_product.mp ha).1
    have h₂ := mem_Icc.mp hc
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hm,
      mem_product.mpr ⟨mem_Icc.mpr (by simp only [g,F]; omega),h₁⟩⟩,hn _ he⟩
  intro p hp r hr he
  have h₁ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have h₂ := mem_product.mp (mem_filter.mp (mem_filter.mp hr).1).1
  have hv := Prod.mk.inj (show (bead S w n p.1,bead S w n p.2) =
      (bead S w n r.1,bead S w n r.2) from congrArg Prod.fst he)
  exact Prod.ext (hi h₁.1 h₂.1 hv.1) (hi h₁.2 h₂.2 hv.2)

end Drawing

end Directions.BandGap.Lift.Rank.Wild
