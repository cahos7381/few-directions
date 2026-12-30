/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.CountRun

/-!
# Correctness of the subset counter
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


namespace Count

theorem select_eq (d : ℕ) (xs : List ℕ) (P : List ℕ → Bool) (Q : Finset ℕ → Prop)
    (hn : xs.Nodup)
    (h : ∀ ys : List ℕ, ys.Nodup → ys.toFinset ⊆ xs.toFinset → (P ys = true ↔ Q ys.toFinset)) :
    select P d xs = ((xs.toFinset.powersetCard d).filter Q).card := by
  induction xs generalizing P Q d with
  | nil =>
    have he := h [] (by simp) (by simp)
    cases d with
    | zero => by_cases ha : Q ∅ <;> simp [select,he,filter_singleton,ha]
    | succ d =>
      rw [select,List.toFinset_nil,powersetCard_eq_empty.mpr (by simp)]
      simp
  | cons x xs ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hn
    have hx : x ∉ xs.toFinset := by simpa using h₁
    cases d with
    | zero =>
      have he := h [] (by simp) (by simp)
      simp only [List.toFinset_nil] at he
      by_cases ha : Q ∅ <;> simp [select,he,filter_singleton,ha]
    | succ d =>
      have hi : xs.toFinset ⊆ (x::xs).toFinset := by simp
      have hs := ih (d+1) P Q h₂ (fun ys hy hu => h ys hy (hu.trans hi))
      have ht := ih d (fun ys => P (x::ys)) (fun s => Q (insert x s)) h₂ (by
        intro ys hy hu
        have hl : x ∉ ys := fun hm => hx (hu (List.mem_toFinset.mpr hm))
        simpa only [List.toFinset_cons] using
          h (x::ys) (List.nodup_cons.mpr ⟨hl,hy⟩)
            (by simpa only [List.toFinset_cons] using insert_subset_insert x hu))
      let A := (xs.toFinset.powersetCard (d+1)).filter Q
      let B := (xs.toFinset.powersetCard d).filter (fun s => Q (insert x s))
      have hd : Disjoint A (B.image (insert x)) := by
        rw [disjoint_left]
        intro ys hy hv
        obtain ⟨zs,hz,rfl⟩ := mem_image.mp hv
        exact hx ((mem_powersetCard.mp (mem_filter.mp hy).1).1 (mem_insert_self ..))
      have hj : Set.InjOn (insert x) (B : Set (Finset ℕ)) := by
        intro s hs t ht he
        have hu : x ∉ s := fun h => hx ((mem_powersetCard.mp (mem_filter.mp hs).1).1 h)
        have hv : x ∉ t := fun h => hx ((mem_powersetCard.mp (mem_filter.mp ht).1).1 h)
        simpa [hu,hv] using congrArg (fun r : Finset ℕ => r.erase x) he
      rw [select,hs,ht,List.toFinset_cons,powersetCard_succ_insert hx,
        filter_union,filter_image,card_union_of_disjoint hd,card_image_of_injOn hj]

end Count

end Fourteen
