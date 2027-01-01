/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.MarkTable
public import Odd31.Even.EvenCount
public import Odd31.Even.EvenAsym

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Punctured

/-! This census concerns only those even configurations with an odd
critical completion outside the four families. -/

def classes (p : Finset ℂ → Prop) : Set (Set (Finset ℂ)) :=
  {A | ∃ P : Finset ℂ, ∃ a, Completion P a ∧ ¬FourFamilies (insert a P) ∧
    p P ∧ affineClass P=A}

theorem classes_eq {p q : Finset ℂ → Prop}
    (h : ∀ P a, Completion P a → (p P ↔ q (insert a P))) :
    classes p = puncturedClasses q := by
  ext A
  exact exists_congr fun P => exists_congr fun a => and_congr_right fun ha =>
    and_congr_right fun _ => and_congr_left' (h P a ha)

def counts : List ℕ := Atlas.orbitTable ++ [3,5,7,3,5,5,5]

theorem orbit_counts : sporadics.map orbitCount = counts := by
  rw [sporadics,List.map_append,Atlas.orbitCounts,asymmetric_orbitCounts,counts]

theorem total : (classes (fun _ => True)).ncard = 691 := by
  rw [classes_eq (q := fun _ => True) (fun _ _ _ => Iff.rfl),puncturedClasses_total,orbit_counts]
  decide +kernel

def census : ℕ → ℕ
  | 6 => 8
  | 8 => 25
  | 10 => 85
  | 12 => 98
  | 14 => 87
  | 16 => 111
  | 18 => 22
  | 20 => 41
  | 22 => 57
  | 24 => 26
  | 26 => 9
  | 28 => 39
  | 30 => 9
  | 32 => 11
  | 34 => 23
  | 36 => 6
  | 44 => 9
  | 46 => 15
  | 48 => 10
  | _ => 0

def weighted (a : List ℕ) (b : List Bool) : ℕ :=
  (((a.zip b).filter Prod.snd).map Prod.fst).sum

theorem weighted_eq (p : Finset ℂ → Prop) (L : List (Finset ℂ)) :
    (L.map (fun Q => if p Q then orbitCount Q else 0)).sum =
    weighted (L.map orbitCount) (L.map (fun Q => decide (p Q))) := by
  unfold weighted
  induction L with
  | nil => rfl
  | cons Q L ih => by_cases h : p Q <;> simp [h,ih]

theorem size_flags (n : ℕ) :
    sporadics.map (fun Q => @decide (Q.card=n+1) (Classical.propDecidable _)) =
      (Atlas.specs.map Atlas.order ++ [7,7,9,11,13,13,13]).map (fun i => i == n+1) := by
  have hh : sporadics.map card = Atlas.specs.map Atlas.order ++ [7,7,9,11,13,13,13] := by
    rw [sporadics,List.map_append,Atlas.catalogue_sizes,asymmetric_sizes]
  rw [←hh,List.map_map]
  exact List.map_congr_left (fun Q _ => by apply Bool.eq_iff_iff.mpr; simp)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem by_size (n : ℕ) : (classes (fun P => P.card=n)).ncard = census n := by
  rw [classes_eq (q := fun Q => Q.card=n+1) (by
      intro P a ha
      rw [card_insert_of_notMem ha.1,Nat.add_right_cancel_iff]),
    puncturedClasses_count _ (fun _ F h => by rw [card_image_of_injective _ F.injective,h])]
  by_cases hn : n<49
  · rw [weighted_eq,orbit_counts,size_flags]
    have ht : ∀ i : Fin 49, weighted counts
        ((Atlas.specs.map Atlas.order ++ [7,7,9,11,13,13,13]).map
          (fun t => t == i.val+1)) = census i.val := by decide +kernel
    exact ht ⟨n,hn⟩
  have hz : ∀ Q ∈ sporadics, (@ite ℕ (Q.card=n+1) (Classical.propDecidable _) (orbitCount Q) 0) = 0 := by
    intro Q hQ
    have h := sporadics_valid hQ
    exact ite_eq_right (fun e => h.2 ((jamison (by omega : 50 ≤ Q.card)).mp h.1))
  rw [List.map_congr_left hz]
  have he : census n = 0 := by unfold census; split <;> omega
  rw [he]
  simp

end Punctured

end Directions.Critical
