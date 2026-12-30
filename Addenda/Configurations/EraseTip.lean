module

public import Addenda.Configurations.EraseCube

/-!
# Exactly three or zero valid parameters have a prescribed cubic tip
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

open Atoms Frequency

theorem sat_in (hh : 0 < h) (ht : 3 ∣ h) (ha : a ∈ roots h) : satellites a ⊆ roots h := by
  have hw := cube_in hh ht
  have hv : cube^2 ∈ roots h := by rw [pow_two];exact mul_mem_roots hh hw hw
  exact insert_subset (mul_mem_roots hh hw ha) (singleton_subset_iff.mpr (mul_mem_roots hh hv ha))

theorem tri_in (hh : 0 < h) (ht : 3 ∣ h) (ha : a ∈ roots h) : triangle a ⊆ roots h :=
  insert_subset ha (sat_in hh ht ha)

theorem can_spin (hh : 0 < h) (he : Even h) (ht : 3 ∣ h) (hp : p ∈ roots h) (hx : t ∈ roots h) :
    (tips h p t).Nonempty ↔ hasSpin h (scale p t) := by
  have hn := unit_ne (roots_unit hh hp)
  rw [hasSpin,scaled_cube hh ht hp he hx]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨ha,hs⟩ := mem_filter.mp ha
    obtain ⟨ha,hf⟩ := mem_filter.mp ha
    rw [spin_test hn,hs] at hf
    refine ⟨?_,hf⟩
    rw [←(spin_iff hn).mp hs,←pow_mul,Nat.mul_div_cancel' ht]
    exact (mem_roots hh).mp ha
  rintro ⟨hr,hf⟩
  obtain ⟨a,ha,hg⟩ := cube_exists hh ht hr
  have hs := (spin_iff hn).mpr hg
  exact ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨ha,(spin_test hn).mpr (by rwa [hs])⟩,hs⟩⟩

theorem tip_card (hh : 0 < h) (he : Even h) (ht : 3 ∣ h) (hp : p ∈ roots h) (hx : t ∈ roots h) :
    (tips h p t).card = if hasSpin h (scale p t) then 3 else 0 := by
  have hn := unit_ne (roots_unit hh hp)
  split
  next e =>
    obtain ⟨a,ha⟩ := (can_spin hh he ht hp hx).mpr e
    obtain ⟨ha,hs⟩ := mem_filter.mp ha
    obtain ⟨ha,hf⟩ := mem_filter.mp ha
    have h₁ : triangle a ⊆ tips h p t := by
      intro b hb
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨tri_in hh ht ha hb,Seven.narrow.stable hf (tri_pow hb)⟩,
        by rw [spin,tri_pow hb];exact hs⟩
    have h₂ : tips h p t ⊆ (roots h).filter (fun b => b^3 = -(t*p)) := by
      intro b hb
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,(spin_iff hn).mp (mem_filter.mp hb).2⟩
    have hz : 0 ∉ roots h := fun h => unit_ne (roots_unit hh h) rfl
    exact Nat.le_antisymm ((card_le_card h₂).trans (fibres (by decide) hz _))
      ((tri_size (unit_ne (roots_unit hh ha))).symm.le.trans (card_le_card h₁))
  next e =>
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (mt (can_spin hh he ht hp hx).mp e))

end Deletion
end Triple

end Trace

end Directions
