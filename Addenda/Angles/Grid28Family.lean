module

public import Addenda.Angles.Grid28Classes

/-!
# The two or four completions of a sample on a one-hole grid
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace LatticeGrid

variable {A V U B : Finset ℂ} {q j : ℕ}

def parents (k : ℕ) (d : ℂ) (o : Bool) :=
  (catalogue (hole k d)).filter fun X => (AntipodeFree X ↔ o=true)

def children (F : Finset (Finset ℂ)) (h n : ℕ) :=
  F.biUnion fun X => sampleClasses X h n

def mates (d : ℂ) (X : Finset ℂ) := ({X,-X,flip d X,-flip d X} : Finset _)

variable {o : Bool} {Z : Set (Finset ℂ)}

theorem is_parent (hk : 0<k) (hd : d^k= -1) :
    X∈parents k d o ↔ Choice X k d ∧ RigidChoice X ∧ (AntipodeFree X ↔ o=true) := by
  rw [parents,mem_filter,mem_one_hole hk hd,and_assoc]

theorem mates_iff (hk : 0<k) (hd : d^k= -1) (hh : 0<h) (hn : 5≤k*h)
    (hx : X∈catalogue (hole k d)) :
    Y∈mates d X ↔ Y∈catalogue (hole k d) ∧ label h X=label h Y := by
  have he := double_root hk hd
  have ht {U} : U∈catalogue (hole k d) ↔ Solution U (hole k d) :=
    in_catalogue (hole_unit hk d) (hole_odd hk he)
  have s := ht.mp hx
  have hm (hy : Y∈catalogue (hole k d)) :
      Y∈mates d X ↔ label h X=label h Y := by
    rw [same_label hh hk he s (ht.mp hy) hn]
    simp only [mates,mem_insert,mem_singleton]
    tauto
  refine ⟨fun hy => ?_,fun h => (hm h.1).mpr h.2⟩
  have hv : Y∈catalogue (hole k d) := by
    simp only [mates,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact hx
    · exact ht.mpr s.neg
    · exact ht.mpr (s.flip hk he)
    exact ht.mpr (s.flip hk he).neg
  exact ⟨hv,(hm hv).mp hy⟩

theorem types (hx : Choice X k d) (hy : Choice Y k d) (hm : Y∈mates d X) :
    AntipodeFree Y ↔ AntipodeFree X := by
  have hd := unit_ne (roots_unit hx.pos hx.omitted)
  rw [←hy.fixed,←hx.fixed]
  simp only [mates,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact Iff.rfl
  · rw [flip_sign hd,neg_neg]
    exact neg_eq_iff_eq_neg.symm
  · rw [flip_flip hd]
    exact ⟨fun h => (neg_eq_iff_eq_neg.mp h).symm,fun h => (neg_eq_iff_eq_neg.mp h).symm⟩
  rw [flip_sign hd,flip_flip hd,neg_neg,eq_comm]

theorem mates_count (hx : X∈parents k d o) (hk : 0<k) (hd : d^k= -1) :
    (mates d X).card=if o=true then 2 else 4 := by
  obtain ⟨s,hr,hf⟩ := (is_parent hk hd).mp hx
  split
  next ho =>
    have hv := s.fixed.mpr (hf.mpr ho)
    have he : flip d X= -X := neg_eq_iff_eq_neg.mp hv
    have hm : mates d X={X,-X} := by
      ext Y
      simp only [mates,mem_insert,mem_singleton,he,neg_neg]
      tauto
    rw [hm,card_pair hr.not_neg.symm]
  next ho =>
    have hm := mt hf.mp ho
    have he := s.omitted
    exact four_images ((solution_hole hk hd).mpr ⟨s,hr⟩) (hole_rigid hk he)
      (mt (reflection_iff s hr).mp hm) (roots_unit s.pos he) (flip_hole hk he)

end LatticeGrid

end Bands
end Directions
