module

public import Directions.Reduction.Trace27Reflect

/-!
# Extracting two ordered disjoint teams from horizontally separated bands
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

variable {s b r w : ℝ} {X Y : Set ℝ} {P A B : Finset ℂ} {o : ℂ} {D q L h N : ℕ}

theorem horizon_interval (hx : Horizon X) : X.OrdConnected := by
  rcases hx with rfl|⟨_,_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact ordConnected_univ
  · exact ordConnected_Ioc
  · exact ordConnected_Iic
  · exact ordConnected_Ioi

theorem apart_ne (hg : Apart X Y) {x y : ℝ} (hx : x ∈ X) (hy : y ∈ Y) : x ≠ y := by
  obtain ⟨d,hd,hg⟩ := hg
  exact sub_ne_zero.mp (abs_pos.mp (hd.trans_le (hg _ hx _ hy)))

def before (X Y : Set ℝ) := ∀ x ∈ X, ∀ y ∈ Y, x < y

theorem apart_before (hx : Horizon X) (hy : Horizon Y) (hg : Apart X Y) :
    before X Y ∨ before Y X := by
  by_contra hn
  obtain ⟨h₁,h₂⟩ := not_or.mp hn
  unfold before at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨x,hx',y,hy',he⟩ := h₁
  obtain ⟨v,hv,u,hu,hf⟩ := h₂
  rcases le_total y u with h|h
  · exact apart_ne hg hu ((horizon_interval hy).out hy' hv ⟨h,hf⟩) rfl
  · exact apart_ne hg ((horizon_interval hx).out hu hx' ⟨h,he⟩) hy' rfl

def picked (P : Finset ℂ) (o : ℂ) (U : Set (ℝ × ℝ)) :=
  P.filter fun p => axis o p ∈ U

def team (P : Finset ℂ) (o : ℂ) (s b r : ℝ) (X : Set ℝ) :=
  picked P o (band s b r X)

def both (P : Finset ℂ) (o : ℂ) (s b r : ℝ) (X Y : Set ℝ) :=
  team P o s b r X ∪ team P o s b r Y

theorem team_subset (P : Finset ℂ) (o : ℂ) (s b r : ℝ) (X : Set ℝ) :
    team P o s b r X ⊆ P := Finset.filter_subset _ _

theorem both_subset (P : Finset ℂ) (o : ℂ) (s b r : ℝ) (X Y : Set ℝ) :
    both P o s b r X Y ⊆ P := Finset.union_subset (team_subset ..) (team_subset ..)

theorem team_disjoint (P : Finset ℂ) (o : ℂ) (s b r : ℝ) (hg : Apart X Y) :
    Disjoint (team P o s b r X) (team P o s b r Y) := by
  apply Finset.disjoint_left.mpr
  intro p hx hy
  exact apart_ne hg (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1 rfl

theorem both_card (P : Finset ℂ) (o : ℂ) (s b r : ℝ) (hg : Apart X Y) :
    (both P o s b r X Y).card = (team P o s b r X).card + (team P o s b r Y).card :=
  Finset.card_union_of_disjoint (team_disjoint P o s b r hg)

theorem team_earlier (P : Finset ℂ) (o : ℂ) (s b r : ℝ) (he : before X Y) :
    earlier (team P o s b r X) (team P o s b r Y) := by
  intro x hx y hy
  have h := he _ (Finset.mem_filter.mp hx).2.1 _ (Finset.mem_filter.mp hy).2.1
  exact (sub_lt_sub_iff_right o.re).mp h

theorem teams (ht : OrderedEstimate D q L h N) (hp : GeneralSample P N)
    (hx : Horizon X) (hy : Horizon Y) (hg : Apart X Y) (hw : 0 < w)
    (hc : band s b r X ×ˢ band s b r Y ⊆ stripDirections s w)
    (hd : (closedLabels P s w).card ≤ D*(both P o s b r X Y).card)
    (hn : P.card ≤ h*(both P o s b r X Y).card) :
    q*((team P o s b r X).card*(team P o s b r Y).card) <
      (both P o s b r X Y).card^2 + q*L*
      ((internal (team P o s b r X) o s w).card+(both P o s b r X Y).card) := by
  apply ht.either hp (both_subset ..) hn Finset.subset_union_left Finset.subset_union_right hw _ hd
  · intro x hx' y hy'
    exact hc ⟨(Finset.mem_filter.mp hx').2,(Finset.mem_filter.mp hy').2⟩
  · exact (apart_before hx hy hg).imp (team_earlier P o s b r) (team_earlier P o s b r)

end SampleScreen

end Trace
end Directions
