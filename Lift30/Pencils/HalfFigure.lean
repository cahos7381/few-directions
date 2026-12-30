/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfPair
public import Lift30.Incidence.ArbitraryExamples

/-!
# The exact direction count for a two-layer wheel
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
open LinearBound _root_.Directions.Chord

variable {h n : ℕ} {z p : ℂ} {Y : Finset ℂ}

def figure (h : ℕ) (z p : ℂ) := insert 0 (Trim.figure (pair h z) p)

theorem mem_figure {x : ℂ} : x∈figure h z p ↔ x=0 ∨ x= -p ∨ x=p ∨ x∈pair h z := by
  rw [figure,mem_insert,Trim.mem]

namespace Full

variable (f : Full h z) (v : Wheel.Valid h p)
include f

theorem in_roots (hn : 0<n) (hd : h∣n) (hz : z∈roots n) : pair h z ⊆ roots n := by
  obtain ⟨k,rfl⟩ := hd
  intro x hx
  rw [mem_roots hn,pow_mul]
  rcases f.mem.mp hx with he|he
  · rw [he,one_pow]
  rw [he,←pow_mul];exact (mem_roots hn).mp hz

theorem subset (hn : 0<n) (hd : h∣n) (hz : z∈roots n) :
    figure h z p ⊆ Wheel.points n p := by
  intro x hx
  rw [mem_figure] at hx
  rw [Wheel.mem]
  exact hx.imp id (fun hh => hh.imp id (fun h => h.imp id (f.in_roots hn hd hz ·)))

theorem five (p : ℂ) : LineBound (figure h z p) 5 :=
  (((LineBound.of_general f.unit.general).insert_point p).insert_point (-p)).insert_point 0

include v

theorem nonzero : 0 ∉ Trim.figure (pair h z) p := by
  intro h
  rcases Trim.mem.mp h with h|h|h
  · exact neg_ne_zero.mpr v.nz h.symm
  · exact v.nz h.symm
  exact unit_ne (f.unit _ h) rfl

theorem total : (figure h z p).card=2*h+3 := by
  rw [figure,card_insert_of_notMem (f.nonzero v),Trim.size f.unit v.nz v.off,f.size]

theorem unique (hs : Y ⊆ figure h z p) (he : OnConic Y) (hl : 2*h ≤ Y.card) :
    Y = pair h z := by
  have hb : Y \ pair h z ⊆ {0,-p,p} := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    have hz := mem_figure.mp (hs hx)
    simp only [mem_insert,mem_singleton]
    exact hz.imp id (fun q => q.imp id (fun t => t.resolve_right hx'))
  have hk : (Y \ pair h z).card ≤ 3 :=
    (card_le_card hb).trans ((card_insert_le ..).trans (Nat.succ_le_succ card_le_two))
  have hu := circle_determines (show 5 ≤ (Y ∩ pair h z).card by
    have := card_sdiff_add_card_inter Y (pair h z)
    have := f.big
    omega) f.unit he
  refine eq_of_subset_of_card_le ?_ (by rwa [f.size])
  intro x hx
  rcases mem_figure.mp (hs hx) with rfl|rfl|rfl|hm
  · exact (unit_ne (hu _ hx) rfl).elim
  · exact (v.off (by rw [←norm_neg];exact hu _ hx)).elim
  · exact (v.off (hu _ hx)).elim
  exact hm

theorem largest (hs : Y⊆figure h z p) (he : OnConic Y) : Y.card ≤ 2*h := by
  by_contra! hh
  rw [f.unique v hs he hh.le,f.size] at hh
  omega

theorem count_identity :
    (lines (figure h z p)).card + ((pair h z).filter fun x => fan p x∈codes (pair h z)).card =
    5*h := by
  have hs : SymmetricAtZero (Trim.figure (pair h z) p) := by
    intro x hx
    rw [Trim.mem] at hx ⊢
    rcases hx with rfl|rfl|hx
    · right;left;exact neg_neg _
    · exact Or.inl rfl
    exact Or.inr (Or.inr (f.symmetric _ hx))
  have ht : Trim.both (pair h z) = pair h z := by
    refine Subset.antisymm ?_ subset_union_left
    intro x hx
    rcases Trim.mem_both.mp hx with h|h
    · exact h
    simpa using f.symmetric _ h
  have hc : code p ∈ codes (pair h z) := by
    rw [f.directions];exact mem_union_left _ (mem_union_left _ v.axis)
  rw [card_lines,figure,CapSharp.center_codes hs (f.nonzero v),
    Trim.directions f.unit v.nz v.off,ht,insert_eq_of_mem (mem_union_left _ hc)]
  have hu (X Y : Finset ℂ) : X ∪ Y = (Y\X) ∪ X := by
    ext x
    simp only [mem_union,mem_sdiff];tauto
  rw [hu,card_union_of_disjoint sdiff_disjoint,f.count]
  have he := fan_exact v.off f.unit (Subset.refl (codes (pair h z)))
  rw [f.size] at he
  omega

theorem total_count (hn : 0<n) (hd : h∣n) (hz : z∈roots n)
    (he : (Wheel.ends n p).card ≤ (Wheel.ends h p).card) :
    (lines (figure h z p)).card + (Wheel.ends h p).card = 5*h := by
  have hu := f.in_roots hn hd hz
  have hd' : codes (pair h z) ⊆ Directions.layer n (-1) := by
    intro d hd
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp hd
    rw [code_chord (f.unit _ hx) (f.unit _ hy) hxy]
    exact mem_image.mpr ⟨_,mul_mem_roots hn (hu hx) (hu hy),neg_one_mul _⟩
  have ht : (pair h z).filter (fun x => fan p x∈codes (pair h z)) ⊆ Wheel.ends n p := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact (chord_iff hn (hu hx)).mp (hd' he)
  have hs : Wheel.ends h p ⊆ (pair h z).filter (fun x => fan p x∈codes (pair h z)) := by
    intro x hx
    have hy := (mem_filter.mp hx).1
    rw [mem_filter,f.directions]
    exact ⟨mem_union_left _ hy,mem_union_left _ (mem_union_left _ ((v.end_iff hy).mp hx))⟩
  rw [eq_of_subset_of_card_le hs ((card_le_card ht).trans he)]
  exact f.count_identity v

end Full
end HalfFan

end Directions.BandGap.Lift

