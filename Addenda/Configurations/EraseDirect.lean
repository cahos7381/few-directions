module

public import Addenda.Configurations.EraseTip

/-!
# Counting occurrences away from the cubic tip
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

def orbitA (h : ℕ) (p t : ℂ) := (params h p).filter fun a => t ∈ triangle a
def orbitB (h : ℕ) (p t : ℂ) := (params h p).filter fun a => t ∈ insert a (satellites (p/a))

theorem inv_root (hh : 0 < h) (hp : p ∈ roots h) (hx : x ∈ roots h) : p/x ∈ roots h := by
  rw [div_eq_mul_inv]
  exact mul_mem_roots hh hp (inv_mem_roots hh hx)

theorem inv_test (hp : p ≠ 0) (ha : a ≠ 0) (hf : Seven.narrow.test a p) :
    Seven.narrow.test (p/a) p := by
  have hin {k : ℕ} (hb : bounded (p/a) p k) : bounded a p k := by
    have := hb.invert (div_ne_zero hp ha)
    rwa [div_div_cancel₀ hp] at this
  exact ⟨fun hb => hf.1 (hin hb),fun hb => hf.2 (hin hb)⟩

theorem tri_swap (ha : a ≠ 0) (ht : t ∈ triangle a) : a ∈ triangle t := by
  rw [tri_image ha ht]
  exact mem_insert_self ..

theorem sat_swap (ha : a ≠ 0) (ht : t ≠ 0) (hh : t ∈ satellites (p/a)) :
    a ∈ satellites (p/t) := by
  have hx {z : ℂ} (he : t = z*(p/a)) : a = z*(p/t) := by
    field_simp at he ⊢
    linear_combination he
  simp only [satellites,mem_insert,mem_singleton] at *
  exact hh.imp hx hx

theorem cardA (hh : 0 < h) (ht : 3 ∣ h) (hp : p ∈ roots h) (hx : t ∈ roots h) :
    (orbitA h p t).card = if active (scale p t) then 3 else 0 := by
  have hn := unit_ne (roots_unit hh hp)
  have hz := unit_ne (roots_unit hh hx)
  split
  next e =>
    have he : orbitA h p t = triangle t := by
      ext a
      constructor
      · intro ha
        obtain ⟨ha,ht⟩ := mem_filter.mp ha
        exact tri_swap (unit_ne (roots_unit hh (mem_filter.mp ha).1)) ht
      intro ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨tri_in hh ht hx ha,
        Seven.narrow.stable ((param_iff hn).mpr e) (tri_pow ha)⟩,tri_swap hz ha⟩
    rw [he,tri_size hz]
  next e =>
    apply card_eq_zero.mpr
    exact filter_eq_empty_iff.mpr fun _ ha hm =>
      e ((param_iff hn).mp (Seven.narrow.stable (mem_filter.mp ha).2 (tri_pow hm)))


theorem cardB (hh : 0 < h) (ht : 3 ∣ h) (hp : p ∈ roots h) (hx : t ∈ roots h) :
    (orbitB h p t).card = if active (scale p t) then 3 else 0 := by
  have hn := unit_ne (roots_unit hh hp)
  have hz := unit_ne (roots_unit hh hx)
  split
  next e =>
    have hf := (param_iff hn).mpr e
    have he : orbitB h p t = insert t (satellites (p/t)) := by
      ext a
      constructor
      · intro ha
        obtain ⟨ha,hm⟩ := mem_filter.mp ha
        exact mem_insert.mpr ((mem_insert.mp hm).imp Eq.symm
          (sat_swap (unit_ne (roots_unit hh (mem_filter.mp ha).1)) hz))
      intro ha
      rcases mem_insert.mp ha with rfl|ha
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hf⟩,mem_insert_self ..⟩
      have h₁ := sat_in hh ht (inv_root hh hp hx) ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨h₁,
        Seven.narrow.stable (inv_test hn hz hf) (sat_pow ha)⟩,
        mem_insert_of_mem (sat_swap hz (unit_ne (roots_unit hh h₁)) ha)⟩
    have hd : t ∉ satellites (p/t) := fun he => (Seven.narrow.clear hf).inv_ne hz (sat_six he).symm
    rw [he,card_insert_of_notMem hd,sat_size (div_ne_zero hn hz)]
  next e =>
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro a ha hm
    obtain ⟨ha,hf⟩ := mem_filter.mp ha
    apply e
    apply (param_iff hn).mp
    rcases mem_insert.mp hm with rfl|hm
    · exact hf
    exact Seven.narrow.stable (inv_test hn (unit_ne (roots_unit hh ha)) hf) (sat_pow hm)

end Deletion
end Triple

end Trace

end Directions
