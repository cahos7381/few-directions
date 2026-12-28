module

public import Directions.Reduction.OccupancyLevels

/-!
# Excess weight on one line
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

variable {w M : ℂ → ℕ} {r t : ℕ}

def upperSet (V : Finset ℂ) (w : ℂ → ℕ) (a b c : ℂ) :=
  insert a (insert b (layer V w (w c)))

theorem pair_level (ha : a∈V) (hb : b∈V) (hab : a ≠ b) (x : ℂ) :
    det (axis (code (a-b))) x = det (axis (code (a-b))) a ↔ turn a b x = 0 := by
  by_cases hx : x=a
  · simp [hx,turn,det]
  obtain ⟨hu,he⟩ := axis_spec (code_sub_mem ha hb hab)
  have hh : code (a-b) = code (x-a) ↔ turn a b x = 0 := by
    rw [code_sub_swap a b,code_eq_iff_det (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hx)]
    rfl
  rw [← hh]
  exact ⟨fun h => he.symm.trans (collide hu hx h).symm,
    fun h => level_eq hu hx (h.symm.trans he.symm)⟩

theorem heavy_line (hm : capacity V w M) (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b)
    (h₁ : w c ≤ w a) (h₂ : w c ≤ w b) (hh : ∀ x∈layer V w (w c), turn a b x = 0) :
    (∑ x∈V, (w x-w c)) ≤ M (code (a-b))-2*w c := by
  let S := upperSet V w a b c
  have hl : layer V w (w c) ⊆ S :=
    (subset_insert _ _).trans (subset_insert ..)
  have hs : S ⊆ V := insert_subset ha (insert_subset hb (filter_subset ..))
  have hp : ({a,b} : Finset ℂ) ⊆ S := by
    exact insert_subset (mem_insert_self ..) (singleton_subset_iff.mpr
      (mem_insert_of_mem (mem_insert_self ..)))
  have he (x : ℂ) (hx : x∈S) :
      det (axis (code (a-b))) x = det (axis (code (a-b))) a := by
    rw [pair_level ha hb hab x]
    rcases mem_insert.mp hx with rfl|hx'
    · simp [turn,det]
    rcases mem_insert.mp hx' with rfl|h
    · simp [turn,det]
      ring
    exact hh x h
  have hx := hm _ (code_sub_mem ha hb hab) S hs ((card_pair hab).ge.trans (card_le_card hp))
    (fun p hp q hq => (he p hp).trans (he q hq).symm)
  have hi := sum_le_sum_of_subset (f:=fun x => min (w x) (w c)) hp
  rw [sum_pair hab,min_eq_right h₁,min_eq_right h₂] at hi
  have ht : (∑ x∈V, (w x-w c)) = ∑ x∈S, (w x-w c) := by
    refine (sum_subset (f:=fun x => w x-w c) hs ?_).symm
    intro x hx h
    exact Nat.sub_eq_zero_of_le (le_of_not_gt (fun h' => h (hl (mem_filter.mpr ⟨hx,h'⟩))))
  have heq : (∑ x∈S, min (w x) (w c)) + (∑ x∈S, (w x-w c)) = ∑ x∈S, w x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by omega)
  omega

end Occupancy
end Directions
