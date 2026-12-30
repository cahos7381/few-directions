/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowCenter
public import Lift30.Incidence.CapStill

/-!
# Conic concentration on both sides of a triangle-free crossing rectangle
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.SpanCount

open Wiring Wiring.Sectors Observers Rank.Projection
variable {P X A Y U V W : Finset ℂ} {x y z p q : ℂ}
  {B D i j t r s K H L M k u : ℕ} {e f : ℂ × ℂ} {G : Finset (ℂ × ℂ)}

theorem Team.still_left (h : Team P i j U V) (hv : V.Nonempty) : still P U i j := by
  obtain ⟨y,hy⟩ := hv
  exact (h.clear_right y hy).neighbors h.left (fun _ hx => (link (h.cross _ hx _ hy)).symm)

theorem Team.still_right (h : Team P i j U V) (hu : U.Nonempty) : still P V i j := by
  obtain ⟨x,hx⟩ := hu
  exact (h.clear_left x hx).neighbors h.right (fun _ hy => link (h.cross _ hx _ hy))

theorem Team.size (h : Team P i j U V) (hp : Clean P) (hu : U.Nonempty)
    (hv : V.Nonempty) : (hull P U V i j).card ≤ 2*(j-i) := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  apply (card_union_le ..).trans
  rw [two_mul]
  apply Nat.add_le_add
  · exact (h.clear_right _ hy).size hp (h.right hy) (filter_subset _ _)
      (fun _ he => (link ((mem_filter.mp he).2 _ hy)).symm)
  exact (h.clear_left _ hx).size hp (h.left hx) (filter_subset _ _)
    (fun _ he => link ((mem_filter.mp he).2 _ hx))

theorem absorb (hf : Full P X) (hg : General X) (ha : A ⊆ P) (hc : OnConic A)
    (hn : 5 ≤ (A ∩ X).card) : A ⊆ X := by
  obtain ⟨_,q,hq,rfl⟩ := hf
  intro x hx
  refine mem_filter.mpr ⟨ha hx,?_⟩
  by_contra h
  have hu : OnConic (insert x (A ∩ P.filter (fun z => Corners.eval z q = 0))) := by
    obtain ⟨q',hq',h'⟩ := Corners.on_conic.mp hc
    exact Corners.on_conic.mpr ⟨q',hq',fun _ ht => h' _ ((insert_subset hx inter_subset_left) ht)⟩
  have := Corners.limit (q:=q) hg (fun _ hp => (mem_filter.mp hp).2) inter_subset_right hu h
  omega

theorem force_part {c : ℕ} (hc : 0 < c) (h : c*s ≤ r) (h' : r ≤ c*k) : s ≤ k :=
  Nat.le_of_mul_le_mul_left (h.trans h') hc

theorem Team.conic (h : Team P i (i+D*r) U V) (hp : Clean P) (hb : LineBound P B)
    (hu : U.card = r) (hv : V.card = r) (hr : crossThreshold B D ≤ r)
    (he : crossFactor B D*s ≤ r) (hs : 2*B < s) :
    ∃ X, Full P X ∧ General X ∧ s ≤ (U ∩ X).card ∧ s ≤ (V ∩ X).card := by
  have hpos := (crossThreshold_pos _ _).trans_le hr
  obtain ⟨A,ha,_,hc,hl,hy⟩ := still_conic hp.sep hb h.left h.right hu hv
    (h.still_right (card_pos.mp (hu.symm ▸ hpos))) h.cross hr
  obtain ⟨X,hX,hax⟩ := Observers.extend (ha.trans (union_subset h.left h.right)) hc
  have hu' := (force_part (crossFactor_pos _ _) he hl).trans
    (card_le_card (inter_subset_inter (Subset.refl _) hax))
  have hv' := (force_part (crossFactor_pos _ _) he hy).trans
    (card_le_card (inter_subset_inter (Subset.refl _) hax))
  exact ⟨X,hX,(hb.mono hX.sub).general_of_conic hX.conic
    (hs.trans_le (hu'.trans (card_le_card inter_subset_right))),hu',hv'⟩

end Directions.BandGap.Lift.SpanCount
