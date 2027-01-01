/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemChoices

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A finite obstruction using any subset of the required directions. -/

namespace System

open Atlas

variable {P Q : Finset ℂ} {x y z : ℂ} {d : ℕ} {p q u v : V} {S : List V}

variable {A U : List Stroke} {B : Finset Edge}

def viable (d : ℕ) : List (List Stroke) → List Stroke → Bool
  | [], _ => true
  | r::R, U => r.any fun e => U.all (compat d e) && viable d R (e::U)

theorem viable_of_system {R : List (List Stroke)} (hc : Valid P B)
    (hr : ∀ r ∈ R, ∃ e ∈ r, Good e ∧ Seen d B e)
    (hu : ∀ e ∈ U, Good e ∧ Seen d B e) :
    viable d R U = true := by
  induction R generalizing U with
  | nil => rfl
  | cons r R ih =>
    obtain ⟨e,he,hg,hb⟩ := hr _ List.mem_cons_self
    refine List.any_eq_true.mpr ⟨e,he,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · refine List.all_eq_true.mpr fun f hf => ?_
      obtain ⟨hg',hb'⟩ := hu _ hf
      exact (compat_iff hg hg').mpr (hb.compatible hc hb')
    refine ih (fun r' h => hr _ (List.mem_cons_of_mem _ h)) ?_
    intro f hf
    rcases List.mem_cons.mp hf with rfl|h
    · exact ⟨hg,hb⟩
    exact hu _ h

def blocked (d : ℕ) (S : List V) (A : List Stroke) :=
  S.all V.good && A.all (direction d S) && !viable d (A.map (choices d S)) []

theorem blocked_sound (h : blocked d S A = true) : ¬ HasCompleteSystem (board d S) := by
  simp only [blocked,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true] at h
  rintro ⟨B,hc⟩
  apply h.2
  refine viable_of_system hc ?_ (by simp)
  intro r hr
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  exact available hc h.1.1 (List.all_eq_true.mp h.1.2 _ ha)

end System


end Directions.Critical
