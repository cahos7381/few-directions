module

public import Lift30.Background.Groups.CyclicAuditRanks

/-!
# Any actual sample follows a successful branch of the search
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Mask

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M s z offset fuel mask rem : ℕ}

theorem safe (hC : C⊆range N) (hb : Balanced N C) (j : ℕ)
    (hx : Represents u (top C j)) (hy : Represents v (labels N (top C j)))
    (hd : (top C j).card.choose 2+(labels N C).card≤
      C.card.choose 2+(labels N (top C j)).card ∧
      C.card.choose 2+(labels N (top C j)).card≤
        (top C j).card.choose 2+(labels N C).card+b) :
    possible N C.card j (rank C j) b u v=true := by
  induction j generalizing u v b with
  | zero => simp [possible,rank]
  | succ j ih =>
    rw [possible]
    split
    · rfl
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

theorem admissible (hC : C⊆range N) (hb : Balanced N C) :
    test N C.card (labels N C).card=true := by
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
  unfold test
  have hv := safe hC hb N (u:=0) (v:=0) (b:=C.card.choose 2-(labels N C).card)
    (by rw [he];exact zero) (by rw [hl];exact zero) (by rw [hl,he,card_empty];simp;omega)
  rwa [hr] at hv

end Turn.Mask

end Directions
