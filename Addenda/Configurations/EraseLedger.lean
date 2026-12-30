module

public import Addenda.Configurations.EraseSorting

/-!
# Turning witness lists into exact vertex degrees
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

open Packing

structure Ledger (h q : ℕ) (D : List Row) : Prop where
  rows : D.all (ok h q) = true
  nodup : D.Nodup
  size : D.length = table h
  counts : (List.range h).all (report h D) = true

variable {q : ℕ} {D : List Row}

namespace Ledger

variable (s : Ledger h q D) (spec : Spec h q)
include s

theorem inject (hz : IsPrimitiveRoot z h) : Set.InjOn (points z) ↑D.toFinset :=
  fun _ hr _ ht => unique hz (List.all_eq_true.mp s.rows _ (List.mem_toFinset.mp hr))
    (List.all_eq_true.mp s.rows _ (List.mem_toFinset.mp ht))

include spec

theorem all : D.toFinset.image (points (Apex.edge h)) = tests (roots h) (Apex.edge h) := by
  have hz := Apex.edge_root spec.pos
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr fun _ hr =>
      valid spec hz (List.all_eq_true.mp s.rows _ (List.mem_toFinset.mp hr))
  rw [card_image_of_injOn (s.inject hz),List.toFinset_card_of_nodup s.nodup,s.size,
    table,ite_eq_right spec.pos.ne']

theorem count (hn : n < h) :
    degree (roots h) (Apex.edge h) (Apex.edge h ^ n) = D.countP (occurs n) := by
  let z := Apex.edge h
  have hz : IsPrimitiveRoot z h := Apex.edge_root spec.pos
  have he : through (tests (roots h) z) (z^n) = (D.filter (occurs n)).toFinset.image (points z) := by
    rw [through,←s.all spec,List.toFinset_filter]
    ext X
    rw [mem_filter,mem_image,mem_image]
    constructor
    · rintro ⟨⟨r,hr,rfl⟩,ha⟩
      exact ⟨r,mem_filter.mpr ⟨hr,(in_list hz
        (List.all_eq_true.mp s.rows r (List.mem_toFinset.mp hr)) hn).mp ha⟩,rfl⟩
    rintro ⟨r,hr,rfl⟩
    obtain ⟨hr,ha⟩ := mem_filter.mp hr
    exact ⟨⟨r,hr,rfl⟩,(in_list hz
      (List.all_eq_true.mp s.rows r (List.mem_toFinset.mp hr)) hn).mpr ha⟩
  have ht : (D.filter (occurs n)).toFinset ⊆ D.toFinset := by
    rw [List.toFinset_filter]
    exact filter_subset ..
  rw [degree,he,card_image_of_injOn ((s.inject hz).mono (coe_subset.mpr ht)),
    List.toFinset_card_of_nodup (s.nodup.filter _),List.countP_eq_length_filter]

theorem exact (hx : x ∈ roots h) :
    degree (roots h) (Apex.edge h) x = price h (scale (Apex.edge h) x) := by
  have hz := Apex.edge_root spec.pos
  have : NeZero h := ⟨spec.pos.ne'⟩
  obtain ⟨n,hn,rfl⟩ := hz.eq_pow_of_pow_eq_one ((mem_roots spec.pos).mp hx)
  rw [s.count spec hn,at_power spec.large hz]
  exact beq_iff_eq.mp (List.all_eq_true.mp s.counts _ (List.mem_range.mpr hn))

end Ledger

end Deletion
end Triple

end Trace

end Directions
