/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Models.AtlasArithmetic
public import Atlas31.Models.AtlasGeometry

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Finite tests for three distinct spokes, a fourth parallel row and a collinear triple. -/

namespace Atlas

open Complex

variable {P Q : Finset ℂ} {F : PlaneMap} {x y z w : ℂ} {D : Finset ℂ}
  {A B : Finset ℝ} {d : ℕ} {p q u v : V} {W : List (List V)} {R S : List V}

def separation (d : ℕ) (S : List V) (p : V) : Bool :=
  S.any fun q => p.independent d q && S.any fun u =>
    p.independent d u && p.independent d (q.sub u) && p.independent d (q.add u)

def obstruction (d : ℕ) (S : List V) : Bool :=
  S.any fun p => S.any fun q =>
    p.independent d q && (S.any fun u => p.independent d u && q.independent d u) &&
      separation d S p && separation d S q &&
      separation d S (p.sub q) && separation d S (p.add q)

def positive (d : ℕ) (S : List V) : Finset ℂ := (S.map (V.eval d)).toFinset

theorem positive_mem (d : ℕ) (hp : p ∈ S) : p.eval d ∈ doubled (positive d S) :=
  mem_insert_of_mem (mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)))

theorem V.independent_r (h : p.independent d q = true) : q.good = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

theorem V.independent_l (h : p.independent d q = true) : p.good = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

theorem separation_sound (h : separation d S p = true) :
    Split (doubled (positive d S)) (p.eval d) := by
  simp only [separation,List.any_eq_true,Bool.and_eq_true] at h
  obtain ⟨q,hq,ha,u,hu,⟨hb,hc⟩,he⟩ := h
  refine ⟨_,positive_mem d hq,_,positive_mem d hu,V.independent_sound ha,
    V.independent_sound hb,?_,?_⟩
  · rw [←V.sub_eval d (V.independent_r ha) (V.independent_r hb)]
    exact V.independent_sound hc
  rw [←V.add_eval d (V.independent_r ha) (V.independent_r hb)]
  exact V.independent_sound he

theorem obstruction_sound (h : obstruction d S = true) :
    ∃ x y, Frame (doubled (positive d S)) x y := by
  simp only [obstruction,List.any_eq_true,Bool.and_eq_true] at h
  obtain ⟨p,hp,q,hq,⟨⟨⟨⟨ha,u,hu,h₁,h₂⟩,hc⟩,he⟩,hf⟩,hg⟩ := h
  refine ⟨_,_,positive_mem d hp,positive_mem d hq,V.independent_sound ha,
    ⟨_,positive_mem d hu,V.independent_sound h₁,V.independent_sound h₂⟩,
    separation_sound hc,separation_sound he,?_,?_⟩
  · rw [←V.sub_eval d (V.independent_l ha) (V.independent_r ha)]
    exact separation_sound hf
  rw [←V.add_eval d (V.independent_l ha) (V.independent_r ha)]
  exact separation_sound hg

def signed (S : List V) := S ++ S.map V.neg

theorem signed_mem (d : ℕ) (hp : p ∈ signed S) : p.eval d ∈ doubled (positive d S) := by
  rcases List.mem_append.mp hp with h|h
  · exact positive_mem d h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  rw [V.neg_eval]
  exact neg_doubled (positive_mem d hv)

def triple (d : ℕ) (S : List V) : Bool :=
  (signed S).any fun p => p.live d && (signed S).any fun q =>
    q.live d && (q.sub p).live d && (signed S).any fun u =>
      u.live d && (u.sub p).live d && (u.sub q).live d &&
        (q.sub p).parallel d (u.sub p)

theorem V.different (hp : p.live d = true) (hq : q.live d = true)
    (h : (q.sub p).live d = true) : p.eval d ≠ q.eval d := by
  have hh := V.live_sound h
  rw [V.sub_eval d (Bool.and_eq_true_iff.mp hq).1 (Bool.and_eq_true_iff.mp hp).1] at hh
  exact (sub_ne_zero.mp hh).symm

theorem triple_sound (h : triple d S = true) :
    ¬ General ((doubled (positive d S)).erase 0) := by
  simp only [triple,List.any_eq_true,Bool.and_eq_true] at h
  obtain ⟨p,hp,ha,q,hq,⟨hb,hpq⟩,u,hu,⟨⟨hc,hpu⟩,hqu⟩,he⟩ := h
  have hin (v : V) (hv : v ∈ signed S) (h : v.live d = true) :
      v.eval d ∈ (doubled (positive d S)).erase 0 :=
    mem_erase.mpr ⟨V.live_sound h,signed_mem d hv⟩
  have h₁ := V.different ha hb hpq
  have h₂ := V.different ha hc hpu
  intro hg
  apply hg _ (hin _ hp ha) _ (hin _ hq hb) _ (hin _ hu hc) h₁ h₂ (V.different hb hc hqu)
  rw [collinear_iff_turn h₁ h₂,turn,
    ←V.sub_eval d (Bool.and_eq_true_iff.mp hb).1 (Bool.and_eq_true_iff.mp ha).1,
    ←V.sub_eval d (Bool.and_eq_true_iff.mp hc).1 (Bool.and_eq_true_iff.mp ha).1]
  exact V.parallel_sound he

end Atlas


end Directions.Critical
