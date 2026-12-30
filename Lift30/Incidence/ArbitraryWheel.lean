/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpTwin
public import Directions.Occupancy.PairedCharges

/-!
# The direction count for two opposite poles and the centre
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open LinearBound Chord

namespace Wheel

variable {h : ℕ} {p x y : ℂ} {A Y : Finset ℂ}

def points (h : ℕ) (p : ℂ) : Finset ℂ := insert 0 (Trim.figure (roots h) p)

/-- Every vertex in this set has its ray to the pole among the old
directions. Both endpoints of a secant are counted. -/
def ends (h : ℕ) (p : ℂ) : Finset ℂ :=
  (roots h).filter fun x => partner p x ∈ roots h

structure Valid (h : ℕ) (p : ℂ) : Prop where
  big : 8 ≤ h
  even : Even h
  nz : p ≠ 0
  off : ‖p‖ ≠ 1
  axis : code p ∈ roots h

theorem mem : x ∈ points h p ↔ x = 0 ∨ x = -p ∨ x = p ∨ x ∈ roots h := by
  rw [points,mem_insert,Trim.mem]

namespace Valid

variable (v : Valid h p)
include v

theorem pos : 0 < h := lt_of_lt_of_le (by decide) v.big

theorem unit : Phase.UnitSet (roots h) := fun _ hx => roots_unit v.pos hx

theorem symmetric : SymmetricAtZero (Trim.figure (roots h) p) := by
  intro x hx
  rw [Trim.mem] at hx ⊢
  rcases hx with rfl|rfl|hx
  · right;left;exact neg_neg _
  · exact Or.inl rfl
  exact Or.inr (Or.inr (Moving.neg_root v.pos v.even hx))

theorem nonzero : 0 ∉ Trim.figure (roots h) p := by
  intro h
  rcases Trim.mem.mp h with h|h|h
  · exact neg_ne_zero.mpr v.nz h.symm
  · exact v.nz h.symm
  exact unit_ne (v.unit _ h) rfl

theorem size : (points h p).card = h+3 := by
  rw [points,card_insert_of_notMem v.nonzero,Trim.size v.unit v.nz v.off,card_roots v.pos]

theorem five : LineBound (points h p) 5 :=
  (((LineBound.of_general v.unit.general).insert_point p).insert_point (-p)).insert_point 0

theorem unique (hs : Y ⊆ points h p) (he : OnConic Y) (hl : h ≤ Y.card) :
    Y = roots h := by
  have hb : Y \ roots h ⊆ {0,-p,p} := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    have hz := mem.mp (hs hx)
    simp only [mem_insert,mem_singleton]
    exact hz.imp id (fun q => q.imp id (fun t => t.resolve_right hx'))
  have hk : (Y \ roots h).card ≤ 3 :=
    (card_le_card hb).trans ((card_insert_le ..).trans (Nat.succ_le_succ card_le_two))
  have hu := circle_determines (show 5 ≤ (Y ∩ roots h).card by
    have := card_sdiff_add_card_inter Y (roots h)
    have := v.big
    omega) v.unit he
  refine eq_of_subset_of_card_le ?_ (by rwa [card_roots v.pos])
  intro x hx
  rcases mem.mp (hs hx) with rfl|rfl|rfl|hm
  · exact (unit_ne (hu _ hx) rfl).elim
  · exact (v.off (by rw [←norm_neg];exact hu _ hx)).elim
  · exact (v.off (hu _ hx)).elim
  exact hm

theorem largest (hs : Y ⊆ points h p) (he : OnConic Y) : Y.card ≤ h := by
  by_contra! hh
  rw [v.unique hs he hh.le,card_roots v.pos] at hh
  omega

theorem nonellipse : ¬ EllipseOrCentre (points h p) :=
  CapSharp.nonellipse fun _ hs hq => by rw [v.size];exact Nat.add_le_add_right (v.largest hs hq) _

theorem end_iff (hx : x ∈ roots h) :
    x ∈ ends h p ↔ fan p x ∈ roots h := by
  rw [ends,mem_filter,and_iff_right hx]
  constructor
  · intro hy
    rw [←partner_eq (v.unit _ hx)]
    exact Moving.neg_root v.pos v.even (mul_mem_roots v.pos hx hy)
  intro hy
  rw [partner,div_eq_mul_inv]
  exact mul_mem_roots v.pos (Moving.neg_root v.pos v.even hy) (inv_mem_roots v.pos hx)

theorem end_of_through (hx : x ∈ roots h) (hy : y ∈ roots h) (he : Through p x y) :
    x ∈ ends h p := by
  rw [v.end_iff hx,he.fan_eq (v.unit _ hx) v.off]
  exact Moving.neg_root v.pos v.even (mul_mem_roots v.pos hx hy)

theorem codes_eq :
    codes (points h p) = roots h ∪ ((roots h \ ends h p).image (fan p)) := by
  have hl : OneLayer (roots h) h :=
    OneLayer.of_dense v.pos (Subset.refl _) (by rw [card_roots v.pos];have := v.big;omega)
  have ht : Trim.both (roots h) = roots h :=
    Subset.antisymm (Trim.double v.pos v.even (Subset.refl _)) subset_union_left
  rw [points,CapSharp.center_codes v.symmetric v.nonzero,Trim.directions v.unit v.nz v.off,
    Trim.old v.pos v.even hl,ht,insert_eq_of_mem (mem_union_left _ v.axis)]
  refine Subset.antisymm (union_subset subset_union_left (image_subset_iff.mpr ?_))
    (union_subset_union (Subset.refl _) (image_mono _ sdiff_subset))
  intro x hx
  by_cases he : x ∈ ends h p
  · exact mem_union_left _ ((v.end_iff hx).mp he)
  exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,he⟩))

/-- Exact count, including concurrent secants, tangents and the central diameter. -/
theorem count : (lines (points h p)).card + (ends h p).card = 2*h := by
  have hd : Disjoint (roots h) ((roots h \ ends h p).image (fan p)) := by
    refine disjoint_left.mpr ?_
    intro z hz ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact hn ((v.end_iff hx).mpr hz)
  have hi : Set.InjOn (fan p) ↑(roots h \ ends h p) := by
    intro x hx y hy he
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have hy := (mem_sdiff.mp hy).1
    by_contra! hne
    apply hn
    rw [v.end_iff hx,fan_chord (p := p) (x := x) (y := y)
      (fun h => v.off (h.symm ▸ v.unit _ hx)) (fun h => v.off (h.symm ▸ v.unit _ hy)) hne he,
      code_chord (v.unit _ hy) (v.unit _ hx) hne.symm]
    exact Moving.neg_root v.pos v.even (mul_mem_roots v.pos hy hx)
  rw [card_lines,v.codes_eq,card_union_of_disjoint hd,card_image_of_injOn hi]
  have hc := card_sdiff_add_card_eq_card (show ends h p ⊆ roots h from filter_subset ..)
  rw [card_roots v.pos] at hc ⊢
  omega

end Valid
end Wheel

end Directions.BandGap.Lift

