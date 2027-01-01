/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemLatticeProof

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Direction cardinality certificates on integral boards. -/

namespace System

namespace Lattice

variable {L : List Pt} {a b : Bar} {B : List Bar} {R : List ℕ}

theorem xy_injective : Function.Injective xy := by
  intro a b h
  apply Prod.ext
  · exact_mod_cast (show (a.1:ℝ) = (b.1:ℝ) from congrArg Complex.re h)
  exact_mod_cast (show (a.2:ℝ) = (b.2:ℝ) from congrArg Complex.im h)

theorem point_count (h : L.Nodup) : (points L).card = L.length := by
  rw [points,List.toFinset_card_of_nodup (h.map xy_injective),List.length_map]

def direction (a : Bar) := color (edge a)

def same (a b : Bar) := area a b.1 == area a b.2

theorem same_iff (ha : (edge a).1 ≠ (edge a).2) (hb : (edge b).1 ≠ (edge b).2) :
    same a b = true ↔ direction a = direction b := by
  rw [same,beq_iff_eq,direction,direction,collinear_color ha hb]
  change _ ↔ turn (edge a).1 (edge a).2 (xy b.1) = turn (edge a).1 (edge a).2 (xy b.2)
  rw [←area_cast,←area_cast,Int.cast_inj]

def different : List Bar → Bool
  | [] => true
  | a::B => B.all (fun b => !same a b) && different B

theorem different_ok (h : different B = true) (ht : B.all (useful L) = true) :
    (B.map direction).Nodup := by
  induction B with
  | nil => simp
  | cons a B ih =>
    rw [different,Bool.and_eq_true] at h
    rw [List.all_cons,Bool.and_eq_true] at ht
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2 ht.2⟩
    intro hx
    obtain ⟨b,hb,hh⟩ := List.mem_map.mp hx
    have hu := useful_ok (List.all_eq_true.mp ht.2 _ hb)
    have hm := (same_iff (useful_ok ht.1).2.2.1 hu.2.2.1).mpr hh.symm
    simpa [hm] using List.all_eq_true.mp h.1 _ hb

theorem directions_ok (ht : B.all (useful L) = true)
    (hc : (allBars L).all (fun a => B.any (same a)) = true) :
    (B.map direction).toFinset = codes (points L) := by
  ext c
  rw [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (useful_ok (List.all_eq_true.mp ht _ ha)).mem
  intro hm
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_codes.mp hm
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  have hm : p ≠ q := by rintro rfl;contradiction
  have rep : ∃ a ∈ allBars L, (edge a).1 ≠ (edge a).2 ∧ direction a = code (xy p - xy q) := by
    rcases allBars_mem hp hq hm with h|h
    · exact ⟨_,h,hn,code_sub_swap ..⟩
    exact ⟨_,h,hn.symm,rfl⟩
  obtain ⟨a,ha,h₁,h₂⟩ := rep
  obtain ⟨b,hb,hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ ha)
  have hu := useful_ok (List.all_eq_true.mp ht _ hb)
  exact ⟨b,hb,((same_iff h₁ hu.2.2.1).mp hh).symm.trans h₂⟩

def labels (L : List Pt) (R : List ℕ) :=
  let B := R.map (decode L)
  B.all (useful L) && different B && (allBars L).all (fun a => B.any (same a))

theorem lines_count (h : labels L R = true) : (lines (points L)).card = R.length := by
  simp only [labels,Bool.and_eq_true] at h
  rw [card_lines,←directions_ok h.1.1 h.2,List.toFinset_card_of_nodup (different_ok h.1.2 h.1.1),
    List.length_map,List.length_map]

end Lattice

end System


end Directions.Critical
