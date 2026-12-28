module

public import Directions.Conic.LoomTraffic
public import Directions.NearMinimum.WireHeavy

/-!
Summing marked pairs on dyadic scales. Constants are explicit for later
use with a fixed block length and a fixed turn-density threshold.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P X : Finset ℂ} {k t u A C : ℕ}

def bright (P : Finset ℂ) (k t : ℕ) :=
  (family P t).filter fun X => t ≤ (picked P X k).card

theorem picked_le (P X : Finset ℂ) (k : ℕ) : (picked P X k).card ≤ X.card :=
  card_le_card_of_injOn Prod.fst (fun _ h => (from_picked h).1)
    (fun _ h _ h' he => picked_origin h h' he)

theorem in_bright : X ∈ bright P k t ↔ Full P X ∧ t ≤ (picked P X k).card := by
  rw [bright,mem_filter,in_family]
  exact ⟨fun ⟨⟨hf,_⟩,ht⟩ => ⟨hf,ht⟩,fun ⟨hf,ht⟩ => ⟨⟨hf,ht.trans (picked_le P X k)⟩,ht⟩⟩

theorem bright_of_marks (hf : Full P X) (hk : 0 < k)
    (ht : 2*k*t ≤ (marks P X k).card) : X ∈ bright P k t :=
  in_bright.mpr ⟨hf,Nat.le_of_mul_le_mul_left (ht.trans (marks_le P X hk)) (by positivity)⟩

def score (P : Finset ℂ) (k t : ℕ) :=
  ∑ X ∈ bright P k t, (marks P X k).card ^ 2

def tagged (P : Finset ℂ) (k t : ℕ) :=
  (bright P k t).biUnion fun X => marks P X k ×ˢ marks P X k

theorem tagged_le (P : Finset ℂ) (k t : ℕ) :
    (tagged P k t).card ≤ score P k t := by
  simpa only [tagged,score,card_product,sq] using
    card_biUnion_le (s:=bright P k t) (t:=fun X => marks P X k ×ˢ marks P X k)

theorem split_score (P : Finset ℂ) (hk : 0 < k) (t : ℕ) :
    score P k t ≤ 16*k^2*t^2*(bright P k t).card + score P k (2*t) := by
  have hh (X) (_ : X ∈ bright P k t) :
      (marks P X k).card ^ 2 ≤ 16*k^2*t^2 +
      if 2*t ≤ (picked P X k).card then (marks P X k).card^2 else 0 := by
    split
    · exact Nat.le_add_left ..
    next he =>
      have hh := (marks_le P X hk).trans (Nat.mul_le_mul_left _ (le_of_not_ge he))
      exact (Nat.pow_le_pow_left hh 2).trans_eq (by ring)
  apply (sum_le_sum hh).trans_eq
  have he : (bright P k t).filter (fun X => 2*t ≤ (picked P X k).card) =
      bright P k (2*t) := by
    ext X
    simp only [mem_filter,in_bright]
    exact ⟨fun ⟨⟨h,_⟩,h'⟩ => ⟨h,h'⟩,fun ⟨h,h'⟩ => ⟨⟨h,by omega⟩,h'⟩⟩
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm,←sum_filter,he,score]

theorem heavy_score (hp : Regular P) (ht : 36*P.card ≤ t^2) (k : ℕ)
    (hm : ∀ X, Full P X → A*X.card ≤ P.card) :
    A * score P k t ≤ 2*P.card^2 := by
  have hh (X) (h : X ∈ bright P k t) :
      A*(marks P X k).card^2 ≤ P.card*X.card := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card (marks_sub P X k)) 2))
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ (hm X (in_bright.mp h).1)
  rw [score,mul_sum]
  apply (sum_le_sum hh).trans
  rw [← mul_sum]
  have hsub : bright P k t ⊆ family P t := filter_subset ..
  have he := Nat.mul_le_mul_left P.card (sum_le_sum_of_subset (f:=card) hsub)
  have hl := large_incidence hp.gen ht
  unfold totalHits at hl
  linarith only [he,Nat.mul_le_mul_left P.card hl,Nat.zero_le (P.card^2)]

def toll (k : ℕ) := 32*127000000*k^2

theorem score_tail (hp : Regular P) (hk : 0 < k)
    (hm : ∀ X, Full P X → A*X.card ≤ P.card) (ht : 0 < t) :
    t*A*score P k t ≤ 2*t*P.card^2 + A*toll k*P.card^2 := by
  suffices ∀ i t : ℕ, P.card+1 ≤ t+i → 0 < t →
      t*A*score P k t ≤ 2*t*P.card^2 + A*toll k*P.card^2 from
    this (P.card+1) t (by omega) ht
  intro i
  induction i with
  | zero =>
    intro t ht _
    have he : bright P k t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hX
      obtain ⟨hf,hh⟩ := in_family.mp (mem_filter.mp hX).1
      have := card_le_card hf.sub
      omega
    simp [score,he]
  | succ i ih =>
    intro t hn ht
    by_cases ha : 36*P.card ≤ t^2
    · have hs := heavy_score hp ha k hm
      linarith only [Nat.mul_le_mul_left t hs,Nat.zero_le (A*toll k*P.card^2)]
    have hh := ih (2*t) (by omega) (by omega)
    have hb := Tint.counted (κ:=k) (U:=bright P k t) hp ht (by omega)
      (fun _ h => (in_bright.mp h).1) (fun _ h => (in_bright.mp h).2)
    have hc := Nat.mul_le_mul_left (2*t*A) (split_score P hk t)
    unfold toll at hh ⊢
    linarith only [hh,hc,Nat.mul_le_mul_left (32*A*k^2) hb]

theorem score_gain (hp : Regular P) (hn : 0 < P.card) (hk : 0 < k) (ht : 0 < t)
    (ha : 4*C*toll k ≤ t) (hc : P.card^2 ≤ C*(tagged P k t).card) :
    ∃ X, Full P X ∧ P.card < 4*C*X.card := by
  by_contra! hm
  have hs := score_tail hp hk hm ht
  have hd := hc.trans (Nat.mul_le_mul_left C (tagged_le P k t))
  linarith only [hs,Nat.mul_le_mul_left (4*t) hd,Nat.mul_le_mul_right (P.card^2) ha,
    Nat.mul_pos ht (Nat.pow_pos (n:=2) hn)]
end Directions.Wiring.Sectors
