module

public import Lift30.Background.Results.JamisonSmall

/-!
# Checking that a list covers all normalized solutions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Isle

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Mask
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M s z offset fuel mask rem : ℕ}
variable {pool : List ℕ} {W : Finset (Finset ℕ)}
def beyond (pool : List ℕ) (N n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, _, x, _ => k==0 && !pool.contains x
  | j+1, k, b, x, y =>
    if k=0 then !pool.contains x else if k>j+1 then false else
    let s := rotate N j x
    let t := fee N b (s &&& y)
    (decide (n*j≤N*(k-1)) && decide (t≤b) &&
      beyond pool N n j (k-1) (b-t) (x ||| 2^j) (y ||| s)) ||
      beyond pool N n j k b x y

theorem violation (hC : C⊆range N) (hb : Balanced N C) (j : ℕ)
    (hx : Represents u (top C j)) (hy : Represents v (labels N (top C j)))
    (hd : (top C j).card.choose 2+(labels N C).card≤
      C.card.choose 2+(labels N (top C j)).card ∧
      C.card.choose 2+(labels N (top C j)).card≤
        (top C j).card.choose 2+(labels N C).card+b)
    (he : ∀ w, Represents w C → w∉pool) :
    beyond pool N C.card j (rank C j) b u v=true := by
  induction j generalizing u v b with
  | zero =>
    have hh : top C 0=C := by simp [top]
    rw [hh] at hx
    simp [beyond,rank,he u hx]
  | succ j ih =>
    rw [beyond]
    split
    · rename_i hh
      have ht : top C (j+1)=C := by
        rw [top,filter_true_of_mem]
        intro i hi
        by_contra! hl
        have : 0<rank C (j+1) := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hl⟩⟩
        omega
      rw [ht] at hx
      simpa using he u hx
    rw [ite_eq_right (not_lt.mpr (rank_le ..))]
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    by_cases hj : j∈C
    · left
      let A := top C (j+1)
      have hs : A⊆range N := (filter_subset ..).trans hC
      have ha : j∉A := by simp [A,top]
      have ht : top C j⊆C := filter_subset ..
      have hw := monotone ht hC
      have hn := mem_range.mp (hC hj)
      have hl := step hn hs ha
      have hz := rotate_ok hx hs hn
      have hfee := fee_le (meet hz hy) (N:=N)
        (inter_subset_left.trans (image_subset_iff.mpr
          (fun i _ => mem_range.mpr (Nat.mod_lt _ (by omega))))) b
      rw [rank_hit hj,Nat.add_sub_cancel]
      refine ⟨⟨hb _ hj,?_⟩,?_⟩
      · rw [top_hit hj] at hw
        unfold A at *
        omega
      apply ih
      · rw [top_hit hj]
        exact push hx j
      · rw [top_hit hj,label_step ha]
        exact combine hy hz
      refine ⟨by omega,?_⟩
      rw [top_hit hj]
      unfold A at *
      omega
    right
    rw [rank_miss hj]
    rw [←top_miss hj] at hx hy hd
    exact ih hx hy hd

theorem covered (hC : C⊆range N) (hb : Balanced N C)
    (hc : beyond pool N C.card N C.card (C.card.choose 2-(labels N C).card) 0 0=false) :
    ∃ w∈pool, Represents w C := by
  by_contra! hh
  have he' (w) (hw : Represents w C) : w∉pool := fun h => hh w h hw
  have he : top C N=∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    exact hb.not_gt (mem_range.mp (hC ha))
  have hl : labels N (top C N)=∅ := by simp [he,labels,sums]
  have hr : rank C N=C.card := by
    rw [rank,filter_true_of_mem]
    exact fun _ hi => mem_range.mp (hC hi)
  have h := monotone (show top C N⊆C from filter_subset ..) hC
  rw [hl,he,card_empty,show Nat.choose 0 2=0 by decide] at h
  have hv := violation hC hb N (u:=0) (v:=0) (b:=C.card.choose 2-(labels N C).card)
    (by rw [he];exact zero) (by rw [hl];exact zero) (by rw [hl,he,card_empty];simp;omega)
    he'
  rw [hr,hc] at hv
  contradiction

end Turn.Isle

end Directions
