/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.SporadicMain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Size distribution of the affine classes. -/

open ShortAsym
variable {P Q : Finset ℂ}

/-- Entries other than the nineteen positive frequencies are zero. -/
def census : ℕ → ℕ
  | 7 => 2
  | 9 => 5
  | 11 => 18
  | 13 => 23
  | 15 => 15
  | 17 => 19
  | 19 => 4
  | 21 => 6
  | 23 => 7
  | 25 => 4
  | 27 => 1
  | 29 => 4
  | 31 => 2
  | 33 => 1
  | 35 => 2
  | 37 => 1
  | 45 => 1
  | 47 => 1
  | 49 => 1
  | _ => 0

theorem asymmetric_sizes : asymmetric.map card = [7,7,9,11,13,13,13] := by
  simp only [asymmetric,List.map_cons,List.map_nil,triangle_card (by norm_num : (1:ℝ)<2),
    triangle_card g_pos,spike_card r_pos,pentagram_card g_pos,golden.2.2.card,
    cubic.2.2.card,last.2.2.card]

def Atlas.order (q : Atlas.Spec) : ℕ := 2*q.2.flatten.length + 1

theorem Atlas.catalogue_sizes : Atlas.catalogue.map card = Atlas.specs.map Atlas.order := by
  rw [Atlas.catalogue,List.map_map]
  exact List.map_congr_left fun q hq => (Atlas.specs_valid q hq).2.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem sporadics_sizes (n : ℕ) : (sporadics.map card).count n = census n := by
  by_cases hn : n<50
  · rw [sporadics,List.map_append,Atlas.catalogue_sizes,asymmetric_sizes]
    have ht : ∀ i : Fin 50,
        ((Atlas.specs.map Atlas.order) ++ [7,7,9,11,13,13,13]).count i.val = census i.val := by
      decide +kernel
    exact ht ⟨n,hn⟩
  have hz : n ∉ sporadics.map card := by
    intro he
    obtain ⟨P,hP,rfl⟩ := List.mem_map.mp he
    obtain ⟨hc,hf⟩ := sporadics_valid hP
    exact hf ((jamison (le_of_not_gt hn)).mp hc)
  rw [List.count_eq_zero_of_not_mem hz]
  unfold census
  split <;> omega

/-- Exact count in every cardinality, with all non-occurring sizes included. -/
theorem sporadic_census (n : ℕ) :
    (sporadicClasses (fun P => P.card=n)).ncard = census n := by
  rw [sporadicClasses_count _ (fun P => P.card == n)
      (fun _ F h => by rw [card_image_of_injective _ F.injective,h])
      (fun _ _ => beq_iff_eq),←sporadics_sizes,List.count_eq_length_filter,
      List.filter_map,List.length_map]
  rfl

theorem unique_at_size (hp : Critical P) (hf : ¬FourFamilies P)
    (hq : Critical Q) (hg : ¬FourFamilies Q) (he : P.card = Q.card)
    (hn : census P.card = 1) : ∃ F : PlaneMap, P.image F=Q := by
  have hc := (sporadic_census P.card).trans hn
  obtain ⟨A,ha⟩ := Set.ncard_eq_one.mp hc
  have hP : affineClass P ∈ sporadicClasses (fun X => X.card = P.card) :=
    ⟨P,hp,hf,rfl,rfl⟩
  have hQ : affineClass Q ∈ sporadicClasses (fun X => X.card = P.card) :=
    ⟨Q,hq,hg,he.symm,rfl⟩
  rw [ha,Set.mem_singleton_iff] at hP hQ
  exact affineClass_eq.mp (hP.trans hQ.symm)

/-- The only largest sporadic class is the seven by seven square grid. -/
theorem largest_sporadic (hp : Critical P) (hf : ¬FourFamilies P) (hn : 49 ≤ P.card) :
    ∃ F : PlaneMap, P.image F = Seven.grid := by
  have he : P.card=49 := by
    by_contra hw
    exact hf ((jamison (by omega : 50 ≤ P.card)).mp hp)
  exact unique_at_size hp hf Seven.critical Seven.outside (he.trans Seven.card.symm)
    (by rw [he];rfl)

end Directions.Critical
