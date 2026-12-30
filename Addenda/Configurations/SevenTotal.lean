module

public import Addenda.Configurations.SevenCover
public import Addenda.Incidence.Triple

/-!
# Removing the two smaller regular polygons
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Triple
namespace Seven

open Atoms Frequency

variable {φ : Mark → ℂ} {K : ℕ} {i j : Mark} {S T : Finset Mark}


theorem seed_count (g : Grid O (roots h) u h) (F : ℂ → ℂ → Finset ℂ)
    (hs : ∀ a ∈ roots h, F (code u) a ⊆ roots h) :
    (seeds (roots h) (code u) F narrow).card + (zone (roots h) (code u) 60).card +
      (zone (roots h) (code u) 42).card = h + (zone (roots h) (code u) 6).card := by
  have he : seeds (roots h) (code u) F narrow =
      roots h \ (zone (roots h) (code u) 60 ∪ zone (roots h) (code u) 42) := by
    ext a
    rw [mem_seeds,mem_sdiff,mem_union,zone,zone,mem_filter,mem_filter]
    apply and_congr_right
    intro ha
    simp only [narrow,ha,true_and,hs _ ha,and_true,not_or]
  have ht := card_union_add_card_inter (zone (roots h) (code u) 60) (zone (roots h) (code u) 42)
  rw [overlap _ g.code_nz] at ht
  have sub : zone (roots h) (code u) 60 ∪ zone (roots h) (code u) 42 ⊆ roots h :=
    union_subset (filter_subset ..) (filter_subset ..)
  have hu := card_le_card sub
  rw [card_roots g.pos] at hu
  rw [he,card_sdiff_of_subset sub,card_roots g.pos]
  omega

theorem complete (g : Grid O (roots h) u h) (ht : 3 ∣ h) :
    3*(remainder (roots h) u).card + 4*(zone (roots h) (code u) 60).card +
      4*(zone (roots h) (code u) 42).card + 3*(remainder (zone (roots h) (code u) 6) u).card =
    4*h + 3*(remainder (zone (roots h) (code u) 60) u).card +
      3*(remainder (zone (roots h) (code u) 42) u).card + 4*(zone (roots h) (code u) 6).card := by
  have hw := cube_in g.pos ht
  have hw' : cube^2 ∈ roots h := by rw [pow_two];exact mul_mem_roots g.pos hw hw
  have hs {a : ℂ} (ha : a ∈ roots h) : satellites a ⊆ roots h :=
    insert_subset (mul_mem_roots g.pos hw ha)
      (singleton_subset_iff.mpr (mul_mem_roots g.pos hw' ha))
  have h₁ := seed_count g first (fun _ ha => insert_subset (spin_root g.pos g.even g.old ha)
    (insert_subset ha (hs ha)))
  have h₂ := seed_count g second (fun _ ha => insert_subset ha
    (insert_subset (spin_root g.pos g.even g.old ha)
      (hs (by rw [div_eq_mul_inv];exact mul_mem_roots g.pos g.old (inv_mem_roots g.pos ha)))))
  have := formula g
  omega

end Seven
end Triple

end Trace

end Directions
