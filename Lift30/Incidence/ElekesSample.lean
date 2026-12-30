/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ElekesLinear
public import Directions.Occupancy.STSample

/-!
# Counting collinear triples by sampling arbitrary point sets
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open _root_.Directions.ST

variable {P X Y : Finset ℂ} {k D J L : ℕ}

def lineTriples (P : Finset ℂ) := (P.powersetCard 3).filter LineTriple

theorem mem_lineTriples : X ∈ lineTriples P ↔ X ⊆ P ∧ LineTriple X := by
  simp only [lineTriples,mem_filter,mem_powersetCard,LineTriple]
  tauto

theorem LineTriple.not_general (h : LineTriple X) : ¬General X := by
  obtain ⟨hc,h⟩ := h
  obtain ⟨p,q,r,hpq,hpr,hqr,rfl⟩ := card_eq_three.mp hc
  rw [coe_insert,coe_insert,coe_singleton] at h
  intro hg
  exact hg p (by simp) q (by simp) r (by simp) hpq hpr hqr h

theorem drop_triples (P : Finset ℂ) :
    ∃ A ⊆ P, General A ∧ P.card ≤ A.card+(lineTriples P).card := by
  have he (X : Finset ℂ) : ∃ x : ℂ, X ∈ lineTriples P → x ∈ X := by
    by_cases h : X ∈ lineTriples P
    · have hn : X.Nonempty := card_pos.mp (by rw [(mem_lineTriples.mp h).2.1]; decide)
      obtain ⟨x,hx⟩ := hn
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using he
  let B := (lineTriples P).image f
  refine ⟨P \ B,sdiff_subset,?_,card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left card_image_le _)⟩
  by_contra h
  obtain ⟨A,hA,ha⟩ := not_general_triple h
  have h' := mem_lineTriples.mpr ⟨hA.trans sdiff_subset,ha⟩
  exact (mem_sdiff.mp (hA (hf A h'))).2 (mem_image_of_mem f h')

theorem sample_triples (hk : 0 < k) (P : Finset ℂ) :
    ∃ A ⊆ P, General A ∧ k^2*P.card ≤ k^3*A.card+(lineTriples P).card := by
  let F := P.powerset.filter General
  have hF : F.Nonempty := ⟨∅,by simp [F,General]⟩
  obtain ⟨A,hA,ha⟩ := exists_max_image F Finset.card hF
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hA
  refine ⟨A,mem_powerset.mp h₁,h₂,?_⟩
  let y := fun z : ℂ => ({z} : Finset ℂ)
  have hv := sample (P:=P) (b:=1) hk P y
    (fun _ hz => singleton_subset_iff.mpr hz) (fun _ _ => card_singleton _)
  have ht := sample (P:=P) (b:=3) hk (lineTriples P) id
    (fun _ hz => (mem_lineTriples.mp hz).1) (fun _ hz => (mem_lineTriples.mp hz).2.1)
  have hw := Directions.ST.weight (S:=∅) (P:=P) hk (empty_subset _)
  simp only [card_empty,pow_zero,one_mul,disjoint_empty_right,filter_true] at hw
  have hb (X : Finset ℂ) :
      (keep P y X).card ≤ A.card + (keep (lineTriples P) id X).card := by
    have ex : keep P y X = P \ X := by
      ext z
      simp [keep,y]
    have et : keep (lineTriples P) id X = lineTriples (P \ X) := by
      ext U
      simp only [keep,mem_filter,mem_lineTriples,id,subset_sdiff]
      rw [disjoint_comm]
      tauto
    rw [ex,et]
    obtain ⟨B,hB,hg,hb⟩ := drop_triples (P \ X)
    exact hb.trans (Nat.add_le_add_right (ha B
      (mem_filter.mpr ⟨mem_powerset.mpr (hB.trans sdiff_subset),hg⟩)) _)
  have hu := sum_le_sum (s:=P.powerset) fun X _ => Nat.mul_le_mul_left ((k-1)^X.card) (hb X)
  simp only [mul_add,sum_add_distrib,←sum_mul,hw] at hu
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k^P.card by positivity)
  calc
    _ = k^2*(k^P.card*P.card) := by ring
    _ = k^3*(∑ X ∈ P.powerset, (k-1)^X.card*(keep P y X).card) := by rw [←hv];ring
    _ ≤ _ := Nat.mul_le_mul_left (k^3) hu
    _ = _ := by rw [mul_add,ht];ring

theorem sparse_triples (hk : 0 < k) (ht : 2*(lineTriples P).card ≤ k^2*P.card) :
    ∃ A ⊆ P, General A ∧ P.card ≤ 2*k*A.card := by
  obtain ⟨A,hA,hg,ha⟩ := sample_triples hk P
  refine ⟨A,hA,hg,Nat.le_of_mul_le_mul_left ?_ (show 0 < k^2 by positivity)⟩
  rw [show k^2*(2*k*A.card) = 2*(k^3*A.card) by ring]
  omega

theorem LinearChief.triple_bound (h : LinearChief) (hd : 2 ≤ D) (hk : 0 < k) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → (lines P).card ≤ D*P.card →
      2*(lineTriples P).card ≤ k^2*P.card → ArbitraryChief P D := by
  obtain ⟨N,hN⟩ := h.dense hd (show 0 < 2*k by positivity)
  refine ⟨N,?_⟩
  intro P hn hm ht
  obtain ⟨A,hA,hg,ha⟩ := sparse_triples hk ht
  exact hN P hn hm A hA hg ha

end Directions.BandGap.Lift

