module

public import Lift30.Background.Rigidity.Escape28Prototype

/-!
# A bounded alphabet of commensurable gaps on a ranked interval

Intervals here have inclusive rank endpoints. Defects count starting ranks
of consecutive gaps, so an interval of r+1 labels has exactly r trials.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {S : Finset ℝ} {d e μ : ℝ} {a b i j L M B K : ℕ}

theorem at_rank (S : Finset ℝ) (i : ℕ) (hi : i < S.card) : ∃ d ∈ S, rank S d = i := by
  have hh : S.image (rank S) = range S.card := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun _ hx => mem_range.mpr (rank_lt hx)
    rw [card_range,card_image_of_injOn (rank_inj S)]
  exact mem_image.mp (hh.symm ▸ mem_range.mpr hi)

def dir (S : Finset ℝ) (i : ℕ) : ℝ :=
  if h : i < S.card then (at_rank S i h).choose else 0

theorem dir_spec (hi : i < S.card) : dir S i ∈ S ∧ rank S (dir S i) = i := by
  rw [dir,dite_eq_left hi]
  exact (at_rank S i hi).choose_spec

theorem dir_rank (hd : d ∈ S) : dir S (rank S d) = d :=
  rank_inj S (dir_spec (rank_lt hd)).1 hd (dir_spec (rank_lt hd)).2

theorem dir_mono (h : i ≤ j) (hj : j < S.card) : dir S i ≤ dir S j := by
  by_contra! hlt
  have hm := rank_strict (dir_spec hj).1 hlt
  rw [(dir_spec (h.trans_lt hj)).2,(dir_spec hj).2] at hm
  exact hm.not_ge h

def Valid (S : Finset ℝ) (B K : ℕ) (μ : ℝ) (i : ℕ) :=
  ∃ z : ℕ, 1 ≤ z ∧ z ≤ B ∧ (K:ℝ)*|μ*(dir S (i+1)-dir S i)-z| ≤ 1

def defects (S : Finset ℝ) (B K : ℕ) (μ : ℝ) (a b : ℕ) :=
  (Ico a b).filter (fun i => ¬ Valid S B K μ i)

structure Guarded (S : Finset ℝ) (B K M : ℕ) (μ d : ℝ) : Prop where
  mem : d ∈ S
  left : M ≤ rank S d
  right : rank S d+M < S.card
  gaps : ∀ i, rank S d ≤ i+M → i < rank S d+M → Valid S B K μ i

theorem Valid.bounds (hk : 2 ≤ K) (h : Valid S B K μ i) :
    1/2 ≤ μ*(dir S (i+1)-dir S i) ∧ μ*(dir S (i+1)-dir S i) ≤ B+1 ∧
      ∃ z : ℤ, (K:ℝ)*|μ*(dir S (i+1)-dir S i)-z| ≤ 1 := by
  obtain ⟨z,hz,hz',he⟩ := h
  have h₁ : (2:ℝ) ≤ K := by exact_mod_cast hk
  have h₂ : (1:ℝ) ≤ z := by exact_mod_cast hz
  have h₃ : (z:ℝ) ≤ B := by exact_mod_cast hz'
  have h₄ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (μ*(dir S (i+1)-dir S i)-z))
  refine ⟨?_,?_,z,by simpa using he⟩
  · linarith only [h₂,he,h₄,neg_le_abs (μ*(dir S (i+1)-dir S i)-z)]
  linarith only [h₃,he,h₄,le_abs_self (μ*(dir S (i+1)-dir S i)-z)]

theorem chain (hk : 2 ≤ K) (hij : i ≤ j)
    (hv : ∀ r, i ≤ r → r < j → Valid S B K μ r) :
    (j:ℝ)-i ≤ 2*(μ*(dir S j-dir S i)) ∧ μ*(dir S j-dir S i) ≤ (B+1:ℝ)*(j-i:ℝ) ∧
      ∃ z : ℤ, (K:ℝ)*|μ*(dir S j-dir S i)-z| ≤ (j:ℝ)-i := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨by simp,by simp,0,by simp⟩
  | succ j hj ih =>
    obtain ⟨p,q,a,ha⟩ := ih (fun r hr hr' => hv r hr (Nat.lt_succ_of_lt hr'))
    obtain ⟨u,v,b,hb⟩ := (hv j hj (Nat.lt_succ_self _)).bounds hk
    refine ⟨?_,?_,a+b,?_⟩
    · rw [Nat.cast_succ]; linarith only [p,u]
    · rw [Nat.cast_succ]; linarith only [q,v]
    rw [Nat.cast_succ,Int.cast_add,
      show μ*(dir S (j+1)-dir S i)-((a:ℝ)+b) =
        (μ*(dir S j-dir S i)-a)+(μ*(dir S (j+1)-dir S j)-b) by ring]
    apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (Nat.cast_nonneg _)).trans
    rw [mul_add]
    linarith only [ha,hb]

def Comparison (B K : ℕ) (v t : ℝ) : Prop :=
  |v| ≤ 2*|t| ∧ |t| ≤ (B+1:ℝ)*|v| ∧ ∃ z : ℤ, (K:ℝ)*|t-z| ≤ |v|

theorem Comparison.rev {v t : ℝ} (h : Comparison B K v t) : Comparison B K (-v) (-t) := by
  obtain ⟨p,q,z,hz⟩ := h
  unfold Comparison
  rw [abs_neg,abs_neg]
  refine ⟨p,q,-z,?_⟩
  rw [Int.cast_neg,neg_sub_neg,abs_sub_comm]
  exact hz

theorem comparison (hk : 2 ≤ K) (hij : i ≤ j)
    (hv : ∀ r, i ≤ r → r < j → Valid S B K μ r) :
    Comparison B K ((j:ℝ)-i) (μ*(dir S j-dir S i)) := by
  obtain ⟨p,q,h⟩ := chain hk hij hv
  have hh : (i:ℝ) ≤ j := by exact_mod_cast hij
  unfold Comparison
  rw [abs_of_nonneg (sub_nonneg.mpr hh),abs_of_nonneg
    (show 0 ≤ μ*(dir S j-dir S i) by linarith only [p,hh])]
  exact ⟨p,q,by simpa only [abs_of_nonneg (sub_nonneg.mpr hh)] using h⟩

theorem Guarded.compare (h : Guarded S B K M μ d) (hk : 2 ≤ K)
    (hi : rank S d ≤ i+M) (hj : i ≤ rank S d+M) :
    Comparison B K ((i:ℝ)-rank S d) (μ*(dir S i-d)) := by
  have he := dir_rank h.mem
  rcases le_total (rank S d) i with p|p
  · have hc := comparison hk p (fun r hr hu => h.gaps r (by omega) (by omega))
    rwa [he] at hc
  have hc := (comparison hk p (fun r hr hu => h.gaps r (by omega) (by omega))).rev
  rwa [he,neg_sub,← mul_neg,neg_sub] at hc

end Directions.BandGap.Escape28.Clock
