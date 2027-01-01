/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemTest

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Positive witnesses for all represented directions of a direction-critical board. -/

namespace System

open Atlas

variable {P Q : Finset ℂ} {x y z : ℂ} {d : ℕ} {p q u v : V} {S : List V}

variable {e f : Stroke} {R : List Stroke}

def Distinct (a b : Edge) : Prop := color a ≠ color b ∧ Compatible a b

theorem of_list {L : List Edge} (hp : ∀ e ∈ L, Primitive P e)
    (hx : L.Pairwise Distinct) (hc : (lines P).card ≤ L.length) :
    HasCompleteSystem P := by
  have : Std.Symm Distinct :=
    ⟨fun _ _ h => ⟨Ne.symm h.1,Compatible.symm h.2⟩⟩
  have ht (a b : Edge) (ha : a ∈ L.toFinset) (hb : b ∈ L.toFinset) (hn : a ≠ b) :
      Distinct a b := hx.forall (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hn
  have hn : (L.map color).Nodup := List.pairwise_map.mpr (hx.imp fun h => h.1)
  have he : (L.map color).toFinset = codes P := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro c hc
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
      exact (hp _ ha).mem
    rw [List.toFinset_card_of_nodup hn,List.length_map,←card_lines]
    exact hc
  refine ⟨L.toFinset,fun a ha => hp a (List.mem_toFinset.mp ha),?_,?_,?_⟩
  · intro a ha b hb
    rcases eq_or_ne a b with rfl|hh
    · exact Compatible.refl _
    exact (ht _ _ ha hb hh).2
  · intro a ha b hb hh
    exact by_contra fun hn => (ht _ _ ha hb hn).1 hh
  intro c hc
  rw [←he,List.toFinset_map] at hc
  exact mem_image.mp hc

def onBoard (S : List V) (e : Stroke) := S.contains e.1 && S.contains e.2

theorem onBoard_iff : onBoard S e = true ↔ Inside e S := by
  simp only [onBoard,Bool.and_eq_true,List.contains_iff_mem,Inside]

def soundEdge (d : ℕ) (S : List V) (e : Stroke) :=
  onBoard S e && (vec e).live d && clear d S e

def cross (d : ℕ) (e f : Stroke) : Bool :=
  (vec e).independent d (vec f) && compat d e f

def transverse (d : ℕ) : List Stroke → Bool
  | [] => true
  | e::R => R.all (cross d e) && transverse d R

theorem soundEdge_ok (hs : S.all V.good = true) (h : soundEdge d S e = true) :
    Good e ∧ Primitive (board d S) (eval d e) := by
  simp only [soundEdge,Bool.and_eq_true,onBoard_iff] at h
  have he := h.1.1.good hs
  exact ⟨he,(clear_iff h.1.1 hs (he.ne h.1.2)).mp h.2⟩

theorem cross_sound (he : Good e) (hf : Good f)
    (hp : Primitive P (eval d e)) (hq : Primitive P (eval d f)) (h : cross d e f = true) :
    Distinct (eval d e) (eval d f) := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_,(compat_iff he hf).mp h₂⟩
  have hx := V.independent_sound h₁
  rw [he.vec_eval,hf.vec_eval] at hx
  exact fun hh => hx ((code_eq_iff_det (sub_ne_zero.mpr hp.2.2.1.symm)
    (sub_ne_zero.mpr hq.2.2.1.symm)).mp hh)

theorem transverse_sound (hs : S.all V.good = true)
    (hp : R.all (soundEdge d S) = true) (h : transverse d R = true) :
    (R.map (eval d)).Pairwise Distinct := by
  induction R with
  | nil => simp
  | cons e L ih =>
    obtain ⟨hh,hh'⟩ := Bool.and_eq_true_iff.mp h
    rw [List.all_cons,Bool.and_eq_true] at hp
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,ih hp.2 hh'⟩
    intro b hb
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
    obtain ⟨ha,ha'⟩ := soundEdge_ok hs hp.1
    obtain ⟨hb,hb'⟩ := soundEdge_ok hs (List.all_eq_true.mp hp.2 _ hf)
    exact cross_sound ha hb ha' hb' (List.all_eq_true.mp hh _ hf)

def witness (d : ℕ) (S : List V) (R : List Stroke) : Bool :=
  S.all V.good && R.all (soundEdge d S) && transverse d R

theorem witness_sound (h : witness d S R = true)
    (hc : (lines (board d S)).card ≤ R.length) : HasCompleteSystem (board d S) := by
  simp only [witness,Bool.and_eq_true] at h
  refine of_list ?_ (transverse_sound h.1.1 h.1.2 h.2) (by simpa only [List.length_map])
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  exact (soundEdge_ok h.1.1 (List.all_eq_true.mp h.1.2 e he)).2

end System


end Directions.Critical
