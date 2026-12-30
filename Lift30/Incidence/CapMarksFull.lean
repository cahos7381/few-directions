/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapConic
public import Directions.Conic.LoomTotals

/-!
# Marked endpoints for families of conics in individual general position

The sweep only requires distinct real coordinates in the ambient set.
Five-point uniqueness is needed solely for members of the chosen family.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift.CapMarks

open Wiring Wiring.Sectors Observers Sweep Sweep.Equation
variable {P X Y U : Finset ℂ} {x y : ℂ} {r t : ℝ} {d : Bool}

theorem full_same (hx : Full P X) (hy : Full P Y) (hg : General X) (hg' : General Y)
    (hh : 5 ≤ (X ∩ Y).card) : X = Y :=
  Views.Rich.trace.five (O:=P) (Or.inl ⟨hg,hx.equation⟩) (Or.inl ⟨hg',hy.equation⟩) hh

theorem identify (hg : General X) (hg' : General Y) (h : Ribbon P X x y t d)
    (g : Ribbon P Y x y r d) (hr : weaker d r t) : X = Y := by
  apply full_same h.full g.full hg hg'
  obtain ⟨U,hs,ht,hu⟩ := h.points
  have hx : x ∉ U := fun e => (hu x e).1.false
  have hy : y ∉ U := fun e => (hu y e).2.1.false
  have hxy : x ∉ insert y U := by simp [hx,ne_of_apply_ne re h.span.ne]
  have ha : U ⊆ Y := by
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hu z hz
    exact g.fill z (h.full.sub (hs hz)) (level_weaken hr h₁ h₃) (level_weaken hr h₂ h₄)
  have hs' : insert x (insert y U) ⊆ X ∩ Y :=
    insert_subset (mem_inter.mpr ⟨h.src,g.src⟩)
      (insert_subset (mem_inter.mpr ⟨h.dst,g.dst⟩) (subset_inter hs ha))
  have he := card_le_card hs'
  rw [card_insert_of_notMem hxy,card_insert_of_notMem hy] at he
  omega

theorem unique (hg : General X) (hg' : General Y) (h : Ribbon P X x y t d)
    (g : Ribbon P Y x y r d) : X = Y := by
  have hr : weaker d r t ∨ weaker d t r := by
    cases d <;> simp only [weaker,Bool.false_eq_true,ite_false,ite_true] <;> apply le_total
  exact hr.elim (identify hg hg' h g) fun hh => (identify hg' hg g h hh).symm

theorem wrap_bound (Z : Finset (Finset ℂ)) (hg : ∀ X ∈ Z, General X) (x y : ℂ) :
    (Z.filter fun X => Wrap P X x y).card ≤ 2 := by
  let F (d : Bool) := Z.filter fun X => ∃ r, Ribbon P X x y r d
  have hf (d) (_ : d ∈ (univ : Finset Bool)) : (F d).card ≤ 1 := by
    apply card_le_one.mpr
    intro X hx Y hy
    obtain ⟨hX,t,h⟩ := mem_filter.mp hx
    obtain ⟨hY,r,g⟩ := mem_filter.mp hy
    exact unique (hg _ hX) (hg _ hY) h g
  have hs : (Z.filter fun X => Wrap P X x y) ⊆ univ.biUnion F := by
    intro X hx
    obtain ⟨hx,d,ht⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨d,mem_univ _,mem_filter.mpr ⟨hx,ht⟩⟩
  apply ((card_le_card hs).trans card_biUnion_le).trans
  apply (sum_le_sum hf).trans_eq
  simp

theorem picked_repeats (Z : Finset (Finset ℂ)) (hg : ∀ X ∈ Z, General X) (e : ℂ × ℂ) (k : ℕ) :
    (Z.filter fun X => e ∈ picked P X k).card ≤ 12 := by
  apply le_trans _ ((wrap_bound (P:=P) Z hg e.1 e.2).trans (show 2 ≤ 12 by decide))
  apply card_le_card
  intro X hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,(in_stroke.mp (delegates_sub _ _ _ _ he)).2.2.1⟩

theorem board (hP : Set.InjOn re ↑P) : Nonempty (Board P) := by
  obtain ⟨F,hf,_,he⟩ := schedule hP
  have h (x) (hx : x∈P) : ∃ j : ℕ, j<P.card ∧ F j=x := by
    rw [←he] at hx
    obtain ⟨j,hj,hx⟩ := mem_image.mp hx
    exact ⟨j,mem_range.mp hj,hx⟩
  choose! g hg hh using h
  exact ⟨F,hf,g,hg,hh⟩

end Directions.BandGap.Lift.CapMarks
