/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ElekesDense

/-!
# Collinear groups avoiding a sparse family of forbidden pairs
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift

variable {D J L k n : ℕ} {P X Y A : Finset ℂ} {T G : Finset (Finset ℂ)}

/-- No member of G is contained in A. -/
def Avoids (G : Finset (Finset ℂ)) (A : Finset ℂ) : Prop := ∀ e ∈ G, ¬e ⊆ A

theorem Avoids.mono (hg : Avoids G X) (hs : A ⊆ X) : Avoids G A :=
  fun e he hh => hg e he (hh.trans hs)

namespace Avoids

open _root_.Directions.ST

def internal (G : Finset (Finset ℂ)) (X : Finset ℂ) := G.filter fun e => e ⊆ X

theorem prune (G : Finset (Finset ℂ)) (X : Finset ℂ) (hg : ∀ e ∈ G, e.card = 2) :
    ∃ A ⊆ X, Avoids G A ∧ X.card ≤ A.card+(internal G X).card := by
  have he (e : Finset ℂ) : ∃ x : ℂ, e ∈ G → x ∈ e := by
    by_cases h : e ∈ G
    · obtain ⟨x,hx⟩ := card_pos.mp (by rw [hg e h];decide : 0 < e.card)
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using he
  let B := (internal G X).image f
  refine ⟨X \ B,sdiff_subset,?_,card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left card_image_le _)⟩
  intro e h h'
  have hb : e ∈ internal G X := mem_filter.mpr ⟨h,h'.trans sdiff_subset⟩
  exact (mem_sdiff.mp (h' (hf e h))).2 (mem_image_of_mem f hb)

theorem sample_pairs (hk : 0 < k) (G : Finset (Finset ℂ)) (X : Finset ℂ)
    (hg : ∀ e ∈ G, e.card = 2) :
    ∃ A ⊆ X, Avoids G A ∧ k*X.card ≤ k^2*A.card+G.card := by
  let F := X.powerset.filter (Avoids G)
  have hF : F.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    intro e he hs
    have := card_le_card hs
    rw [hg e he,card_empty] at this
    omega
  obtain ⟨A,hA,ha⟩ := exists_max_image F Finset.card hF
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hA
  refine ⟨A,mem_powerset.mp h₁,h₂,?_⟩
  let y := fun z : ℂ => ({z} : Finset ℂ)
  have hv := sample (P:=X) (b:=1) hk X y
    (fun _ hz => singleton_subset_iff.mpr hz) (fun _ _ => card_singleton _)
  have ht := sample (P:=X) (b:=2) hk (internal G X) id
    (fun _ hz => (mem_filter.mp hz).2) (fun e hz => hg e (mem_filter.mp hz).1)
  have hw := Directions.ST.weight (S:=∅) (P:=X) hk (empty_subset _)
  simp only [card_empty,pow_zero,one_mul,disjoint_empty_right,filter_true] at hw
  have hb (Y : Finset ℂ) :
      (keep X y Y).card ≤ A.card + (keep (internal G X) id Y).card := by
    have ex : keep X y Y = X \ Y := by
      ext z
      simp [keep,y]
    have et : keep (internal G X) id Y = internal G (X \ Y) := by
      ext U
      simp only [keep,internal,mem_filter,id,subset_sdiff]
      rw [disjoint_comm]
      tauto
    rw [ex,et]
    obtain ⟨B,hB,hg',hb⟩ := prune G (X \ Y) hg
    exact hb.trans (Nat.add_le_add_right (ha B
      (mem_filter.mpr ⟨mem_powerset.mpr (hB.trans sdiff_subset),hg'⟩)) _)
  have hu := sum_le_sum (s:=X.powerset) fun Y _ => Nat.mul_le_mul_left ((k-1)^Y.card) (hb Y)
  simp only [mul_add,sum_add_distrib,←sum_mul,hw] at hu
  apply le_trans _ (Nat.add_le_add_left (show (internal G X).card ≤ G.card from card_filter_le ..) (k^2*A.card))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k^X.card by positivity)
  calc
    _ = k*(k^X.card*X.card) := by ring
    _ = k^2*(∑ Y ∈ X.powerset, (k-1)^Y.card*(keep X y Y).card) := by rw [←hv];ring
    _ ≤ _ := Nat.mul_le_mul_left (k^2) hu
    _ = _ := by rw [mul_add,ht];ring

theorem fraction (hk : 0 < k) (hg : ∀ e ∈ G, e.card = 2)
    (hb : 2*G.card ≤ k*X.card) : ∃ A ⊆ X, Avoids G A ∧ X.card ≤ 2*k*A.card := by
  obtain ⟨A,hs,hu,hc⟩ := sample_pairs hk G X hg
  refine ⟨A,hs,hu,Nat.le_of_mul_le_mul_left ?_ hk⟩
  rw [show k*(2*k*A.card) = 2*(k^2*A.card) by ring]
  omega

end Avoids

theorem dense_allowed (D k J L : ℕ) (hd : 2 ≤ D) (hj : 0 < J) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → (lines P).card ≤ D*P.card →
      ¬ArbitraryChief P D → ∀ X ⊆ P, P.card ≤ J*X.card →
      ∀ G : Finset (Finset ℂ), (∀ e ∈ G, e.card=2) → G.card ≤ L*P.card →
        ∃ A ⊆ X, A.card = k ∧ Collinear ℝ (A : Set ℂ) ∧ Avoids G A := by
  let r := 2*(L*J)+1
  have hr : 0 < r := by unfold r;omega
  obtain ⟨N,hN⟩ := dense_line D k (J*(2*r)) hd (by positivity)
  refine ⟨N,?_⟩
  intro P hn hm hp X hs hx G hg hb
  have h' : 2*G.card ≤ r*X.card := by
    apply le_trans _ (Nat.mul_le_mul_right X.card (Nat.le_succ (2*(L*J))))
    rw [mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left 2 (hb.trans (Nat.mul_le_mul_left L hx))
  obtain ⟨A,hA,ha,hc⟩ := Avoids.fraction hr hg h'
  obtain ⟨Y,hY,hk,hy⟩ := hN P hn hm hp A (hA.trans hs)
    (by rw [mul_assoc];exact hx.trans (Nat.mul_le_mul_left J hc))
  exact ⟨Y,hY.trans hA,hk,hy,ha.mono hY⟩

end Directions.BandGap.Lift
