module

public import Addenda.Configurations.AxisClosure

/-!
# Overlap equals half the number of parallel chords on the symmetric core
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

theorem mem_core : x ∈ core A ↔ x ∈ A ∧ -x ∈ A := mem_filter

theorem core_sub (A : Finset ℂ) : core A ⊆ A := filter_subset .. 

theorem core_size (ha : 0 ∉ A) : (core A).card = 2*(diameters A).card := by
  rw [core,←diam_decomp,card_biUnion (diam_pair A),sum_congr rfl
    (fun X h => show (id X).card = 2 from diam_size ha h),sum_const,smul_eq_mul,mul_comm]

theorem Pair.orbit_mem (q : Pair O A u (-u)) (hx : x ∈ core A) (hm : mate (code u) x ∈ core A)
    (hd : x ≠ mate (code u) x) : orbit4 (code u) x ∈ overlap A (code u) := by
  obtain ⟨hx,hx'⟩ := mem_core.mp hx
  obtain ⟨hm,hm'⟩ := mem_core.mp hm
  have hs : orbit4 (code u) x ⊆ A :=
    insert_subset hx (insert_subset hm (insert_subset hx' (singleton_subset_iff.mpr hm')))
  have hc := q.orbit_size hx hd
  have he : x*mate (code u) x = -code u := (mate_eq (unit_ne (q.unit _ hx))).mp rfl
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs,hc⟩,?_⟩,
    mem_paired.mpr ⟨hs,hc,x,mate (code u) x,-x,-mate (code u) x,rfl,he,by rwa [neg_mul_neg]⟩⟩
  intro z hz
  simp only [orbit4,mem_insert,mem_singleton] at hz ⊢
  rcases hz with rfl|rfl|rfl|rfl <;> simp

theorem Pair.overlap_union (q : Pair O A u (-u)) :
    (overlap A (code u)).biUnion id = (edges (core A) (code u)).biUnion id := by
  rw [edge_union (fun h => q.zero (core_sub A h))]
  ext x
  rw [mem_biUnion,mem_filter]
  constructor
  · rintro ⟨X,hX,hx⟩
    obtain ⟨hf,hg⟩ := mem_inter.mp hX
    have hh := (mem_paired.mp hg).1
    have hv := (mem_filter.mp hf).2
    obtain ⟨hm,hd⟩ := paired_at q.zero hg hx
    exact ⟨mem_core.mpr ⟨hh hx,hh (hv _ hx)⟩,mem_core.mpr ⟨hh hm,hh (hv _ hm)⟩,hd⟩
  rintro ⟨hx,hm,hd⟩
  exact ⟨_,q.orbit_mem hx hm hd,mem_insert_self ..⟩

theorem Pair.overlap_card (q : Pair O A u (-u)) :
    2*(overlap A (code u)).card = (edges (core A) (code u)).card := by
  have hc := congrArg Finset.card q.overlap_union
  rw [card_biUnion q.overlap_disjoint,sum_congr rfl
    (fun X (h : X ∈ overlap A (code u)) => show (id X).card = 4 from (mem_paired.mp (mem_inter.mp h).2).2.1),
    sum_const,smul_eq_mul,edge_union (fun h => q.zero (core_sub A h)),
    ←edge_count (fun h => q.zero (core_sub A h))] at hc
  omega

theorem Pair.overlap_cap (q : Pair O A u (-u)) :
    4*(overlap A (code u)).card ≤ A.card := by
  have := (edge_cap (fun h => q.zero (core_sub A h)) (code u)).trans (card_le_card (core_sub A))
  have := q.overlap_card
  omega

end Trace

end Directions
