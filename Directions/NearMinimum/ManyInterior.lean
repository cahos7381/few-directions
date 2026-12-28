module

public import Directions.NearMinimum.PairedRange

/-!
# The full high interval with as few as six hull vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Moving

open Cardinal

variable {P : Finset ℂ} {p : ℂ} {n m k : ℕ}

theorem inner_insert (hp : p ∈ interior (convexHull ℝ (P : Set ℂ))) :
    innerPoints (insert p P) = insert p (innerPoints P) := by
  have he : convexHull ℝ (↑(insert p P : Finset ℂ) : Set ℂ) = convexHull ℝ (P : Set ℂ) := by
    apply Set.Subset.antisymm _ (convexHull_mono (coe_subset.mpr (subset_insert ..)))
    apply convexHull_min _ (convex_convexHull ..)
    rw [coe_insert]
    exact Set.insert_subset (interior_subset hp) (subset_convexHull ℝ _)
  ext x
  rw [mem_inner,he,mem_insert,mem_insert,mem_inner]
  constructor
  · rintro ⟨h,hi⟩
    exact h.imp_right (fun hx => ⟨hx,hi⟩)
  rintro (rfl|⟨hx,hi⟩)
  · exact ⟨Or.inl rfl,hp⟩
  exact ⟨Or.inr hx,hi⟩

theorem more (hn : 3 ≤ n) (h : Attains n k m) :
    Cardinal.mk (multiClasses (n+1) (k+1) (m+n)) = 𝔠 := by
  obtain ⟨P,rfl,hg,rfl,rfl⟩ := h
  obtain ⟨S,hS,f,hi,hf⟩ := fresh_family P isOpen_interior (hg.hull_interior hn)
  refine many_marked (span_plane hg hn) hS f (fun i => insert (f i) P) hi
    (fun _ _ => subset_insert ..) (fun _ _ => mem_insert_self ..) ?_
  intro i hs
  obtain ⟨hp,hfr⟩ := hf i hs
  have hn : f i ∉ innerPoints P := fun hx => hfr.1 (mem_inner.mp hx).1
  exact ⟨_,Twin.general_add hg hfr.inj,card_insert_of_notMem hfr.1,
    by rw [inner_insert hp,card_insert_of_notMem hn],hfr.count,rfl⟩

/-- No assumption on the density of the hull is needed. -/
theorem all_two (hk : k+6 ≤ n) (hl : 2*n ≤ m) (hu : m ≤ n.choose 2) :
    Cardinal.mk (multiClasses n k m) = 𝔠 := by
  induction k generalizing n m with
  | zero => exact high_endpoint (by omega) (by omega) (by omega) hu
  | succ k ih =>
    by_cases hs : 2*(k+1)+2 ≤ n
    · exact high_endpoint (by omega) hs (by omega) hu
    by_cases hm : m+4 ≤ 3*n
    · exact Trim.middle_range hk (by omega) (by omega) (Or.inl hl) hm
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [Nat.choose_succ_succ,Nat.choose_one_right] at hu
    change m ≤ a+a.choose 2 at hu
    have ht := ih (by omega : k+6 ≤ a) (by omega : 2*a ≤ m-a) (by omega)
    have hv := more (by omega : 3 ≤ a) (multi_some ht)
    rwa [Nat.sub_add_cancel (by omega : a ≤ m)] at hv

/-- The first two levels below 2n also have continuum many classes
unless the total is even, the interior count odd and at least half. -/
theorem high_six (hk : k+6 ≤ n) (hl : 2*n ≤ m+2) (hu : m ≤ n.choose 2)
    (hw : 2*n ≤ m ∨ Odd n ∨ Even k ∨ 2*k+2 ≤ n) :
    Cardinal.mk (multiClasses n k m) = 𝔠 := by
  by_cases hm : 2*n ≤ m
  · exact all_two hk hm hu
  by_cases hs : 2*k+2 ≤ n
  · exact high_endpoint (by omega) hs hl hu
  exact Trim.middle_range hk (by omega) hl (by tauto) (by omega)

end Moving

end Directions
