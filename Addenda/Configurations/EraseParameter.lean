module

public import Addenda.Configurations.EraseDirect

/-!
# Counts of parameters whose quadrangles meet the marked vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

def touching (h : ℕ) (p t : ℂ) (F : ℂ → ℂ → Finset ℂ) :=
  (seeds (roots h) p F Seven.narrow).filter fun a => t ∈ F p a

def genericCount (h e : ℕ) : ℕ :=
  (if active e then 3 else 0) + (if hasSpin h e then 3 else 0)

theorem admissibleA (hh : 0 < h) (he : Even h) (ht : 3 ∣ h) (hp : p ∈ roots h) :
    seeds (roots h) p first Seven.narrow = params h p := by
  ext a
  rw [mem_seeds,params,mem_filter]
  exact and_congr_right fun ha => and_iff_left
    (insert_subset (spin_root hh he hp ha) (tri_in hh ht ha))

theorem admissibleB (hh : 0 < h) (he : Even h) (ht : 3 ∣ h) (hp : p ∈ roots h) :
    seeds (roots h) p second Seven.narrow = params h p := by
  ext a
  rw [mem_seeds,params,mem_filter]
  exact and_congr_right fun ha => and_iff_left
    (insert_subset ha (insert_subset (spin_root hh he hp ha) (sat_in hh ht (inv_root hh hp ha))))

theorem countA (hh : 0 < h) (he : Even h) (ht : 3 ∣ h) (hp : p ∈ roots h) (hx : t ∈ roots h) :
    (touching h p t first).card = genericCount h (scale p t) := by
  have hm : touching h p t first = orbitA h p t ∪ tips h p t := by
    rw [touching,admissibleA hh he ht hp]
    ext a
    simp only [first,mem_insert,orbitA,tips,mem_filter,mem_union]
    grind
  have hd : Disjoint (orbitA h p t) (tips h p t) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨ha,hm⟩ := mem_filter.mp ha
    obtain ⟨ha,hf⟩ := mem_filter.mp ha
    exact (Seven.narrow.clear hf).spin_ne (unit_ne (roots_unit hh ha)) (unit_ne (roots_unit hh hp))
      (by rw [(mem_filter.mp hb).2,tri_six hm])
  rw [hm,card_union_of_disjoint hd,cardA hh ht hp hx,tip_card hh he ht hp hx,genericCount]

theorem countB (hh : 0 < h) (he : Even h) (ht : 3 ∣ h) (hp : p ∈ roots h) (hx : t ∈ roots h) :
    (touching h p t second).card = genericCount h (scale p t) := by
  have hm : touching h p t second = orbitB h p t ∪ tips h p t := by
    rw [touching,admissibleB hh he ht hp]
    ext a
    simp only [second,mem_insert,orbitB,tips,mem_filter,mem_union]
    grind
  have hd : Disjoint (orbitB h p t) (tips h p t) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨ha,hm⟩ := mem_filter.mp ha
    obtain ⟨ha,hf⟩ := mem_filter.mp ha
    have hn := unit_ne (roots_unit hh ha)
    have hz := unit_ne (roots_unit hh hp)
    have hi := (mem_filter.mp hb).2
    rcases mem_insert.mp hm with hh|hh
    · exact spin_ne_self (Seven.narrow.clear hf) hn hz (hi.trans hh)
    exact (Seven.narrow.clear hf).third_ne hn hz (by rw [hi,sat_six hh])
  rw [hm,card_union_of_disjoint hd,cardB hh ht hp hx,tip_card hh he ht hp hx,genericCount]

end Deletion
end Triple

end Trace

end Directions
