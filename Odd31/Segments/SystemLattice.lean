/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemClique
public import Odd31.Segments.SystemOrder

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Integral coordinates and primitive-edge enumeration for independent examples. -/

namespace System

namespace Lattice

abbrev Pt := ℤ × ℤ
abbrev Bar := Pt × Pt

def xy (u : Pt) : ℂ := ⟨u.1,u.2⟩

def points (L : List Pt) := (L.map xy).toFinset

def edge (a : Bar) : Edge := (xy a.1,xy a.2)

def area (a : Bar) (u : Pt) :=
  (a.2.1-a.1.1)*(u.2-a.1.2) - (a.2.2-a.1.2)*(u.1-a.1.1)

def interior (a : Bar) (u : Pt) :=
  area a u == 0 &&
  decide ((u.1-a.1.1)*(u.1-a.2.1)+(u.2-a.1.2)*(u.2-a.2.2)<0)

def visible (L : List Pt) (a : Bar) := L.all fun u => !interior a u

def adj (a b : Bar) :=
  let x := area a b.1
  let y := area a b.2
  x != y && (decide (x*y ≤ 0) || decide (area b a.1 * area b a.2 ≤ 0))

def allBars : List Pt → List Bar
  | [] => []
  | p::L => L.map (Prod.mk p) ++ allBars L

def vertices (L : List Pt) := (allBars L).filter (visible L)

def decode (L : List Pt) (n : ℕ) : Bar :=
  (L[n/100]?.getD (0,0),L[n%100]?.getD (0,0))

variable {L : List Pt} {a b : Bar} {u p q : Pt} {e f : Edge} {P : Finset ℂ}

theorem area_cast (a : Bar) (u : Pt) :
    (area a u : ℝ) = turn (edge a).1 (edge a).2 (xy u) := by
  simp [area,turn,edge,xy,det]

theorem interior_iff (h : (edge a).1 ≠ (edge a).2) :
    interior a u = true ↔ xy u ∈ openSegment ℝ (edge a).1 (edge a).2 := by
  rw [interior,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,between h,←area_cast]
  simp only [edge,xy,perp,det,Complex.sub_re,Complex.sub_im]
  norm_cast
  ring_nf

theorem visible_iff (h : (edge a).1 ≠ (edge a).2) :
    visible L a = true ↔ ∀ z ∈ points L, z ∉ openSegment ℝ (edge a).1 (edge a).2 := by
  simp only [visible,List.all_eq_true,Bool.not_eq_true',←Bool.not_eq_true,interior_iff h,
    points,List.mem_toFinset,List.mem_map,forall_exists_index,and_imp]
  constructor
  · rintro hh z p hp rfl
    exact hh _ hp
  exact fun hh p hp => hh _ p hp rfl

theorem adj_iff (ha : (edge a).1 ≠ (edge a).2) (hb : (edge b).1 ≠ (edge b).2) :
    adj a b = true ↔ Distinct (edge a) (edge b) := by
  rw [Distinct,ne_eq,collinear_color ha hb,Compatible,meets_iff,meets_iff]
  change _ ↔ ¬ turn (edge a).1 (edge a).2 (xy b.1) =
      turn (edge a).1 (edge a).2 (xy b.2) ∧
    (turn (edge a).1 (edge a).2 (xy b.1) * turn (edge a).1 (edge a).2 (xy b.2) ≤ 0 ∨
     turn (edge b).1 (edge b).2 (xy a.1) * turn (edge b).1 (edge b).2 (xy a.2) ≤ 0)
  simp only [adj,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,←area_cast]
  norm_cast

theorem allBars_mem (hp : p ∈ L) (hq : q ∈ L) (hn : p ≠ q) :
    (p,q) ∈ allBars L ∨ (q,p) ∈ allBars L := by
  induction L with
  | nil => simp at hp
  | cons x L ih =>
    rcases List.mem_cons.mp hp with rfl|hp₁ <;> rcases List.mem_cons.mp hq with rfl|hq₁
    · contradiction
    · exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨_,hq₁,rfl⟩))
    · exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨_,hp₁,rfl⟩))
    rcases ih hp₁ hq₁ with h|h
    · exact Or.inl (List.mem_append_right _ h)
    exact Or.inr (List.mem_append_right _ h)

def RepresentsBar (e : Edge) (a : Bar) := edge a = e ∨ edge a = e.swap

theorem RepresentsBar.color_eq (h : RepresentsBar e a) : color (edge a) = color e := by
  rcases h with hh|hh <;> rw [hh]
  exact color_swap _

theorem RepresentsBar.primitive (h : RepresentsBar e a) (he : Primitive P e) :
    Primitive P (edge a) := by
  rcases h with hh|hh <;> rw [hh]
  · exact he
  exact he.swap

theorem RepresentsBar.allowed (h : RepresentsBar e a) (g : RepresentsBar f b)
    (he : Primitive P e) (hf : Primitive P f) (hh : Distinct e f) :
    adj a b = true := by
  apply (adj_iff (h.primitive he).2.2.1 (g.primitive hf).2.2.1).mpr
  refine ⟨by rw [h.color_eq,g.color_eq];exact hh.1,?_⟩
  rcases h with h|h <;> rcases g with g|g <;> rw [h,g]
  · exact hh.2
  · exact hh.2.symm.swap.symm
  · exact hh.2.swap
  exact hh.2.swap.symm.swap.symm

theorem exists_bar (he : Primitive (points L) e) : ∃ a ∈ vertices L, RepresentsBar e a := by
  obtain ⟨p,hp,h₁⟩ := List.mem_map.mp (List.mem_toFinset.mp he.1)
  obtain ⟨q,hq,h₂⟩ := List.mem_map.mp (List.mem_toFinset.mp he.2.1)
  have hn : p ≠ q := by rintro rfl;exact he.2.2.1 (h₁.symm.trans h₂)
  have hx : ∃ a ∈ allBars L, RepresentsBar e a := by
    rcases allBars_mem hp hq hn with h|h
    · exact ⟨_,h,Or.inl (Prod.ext h₁ h₂)⟩
    exact ⟨_,h,Or.inr (Prod.ext h₂ h₁)⟩
  obtain ⟨a,ha,hr⟩ := hx
  have hh := hr.primitive he
  exact ⟨a,List.mem_filter.mpr ⟨ha,(visible_iff hh.2.2.1).mpr hh.2.2.2⟩,hr⟩

end Lattice

end System


end Directions.Critical
