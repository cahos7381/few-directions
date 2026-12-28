module

public import Directions.Classification.Escape28Fixed

/-!
# Charging only newly appearing centers across all dyadic spatial levels
-/

@[expose] public section
noncomputable section

open Finset Complex MeasureTheory Filter
open scoped Classical Topology

namespace Directions.BandGap.Escape28

variable {n a p j J J₀ m : ℕ} {ρ B q : ℝ} {P : Finset ℂ} {x : ℂ} {E : ℕ → Finset ℂ}

def spikes (P : Finset ℂ) (ρ : ℝ) (p j : ℕ) :=
  if 2^(6*p*j) ≤ P.card then pile P ρ j else ∅

def fresh (E : ℕ → Finset ℂ) (j : ℕ) := E (j+1) \ E j

def tower (E : ℕ → Finset ℂ) (J m : ℕ) :=
  (range m).biUnion fun l => fresh E (J+l)

def rough (P : Finset ℂ) (ρ : ℝ) (p J : ℕ) :=
  P.filter fun x => ∃ j ≥ J, x ∈ spikes P ρ p j

theorem late_rate (hp : 0 < p) (hj : 16 ≤ j) (hj' : p ≤ j)
    (hn : 2^(6*p*j) ≤ n) : j ≤ rate n j := by
  have h₁ : p*j ≤ 2^j := by
    have hh := Nat.mul_le_mul_right j hj'
    linarith [many_windows hj,Nat.zero_le (j^2)]
  exact (Nat.le_mul_of_pos_left j hp).trans (rate_lower h₁ hn)

theorem fresh_bound (hs : Slack P B a q) (hB : 0 < B)
    (hu : Sparse P q (P.card/a)) (hq : 0 < q) (hsmall : 16*q ≤ 1)
    (hb : Base B q a ρ) (hp : 0 < p)
    (hj : 16 ≤ j) (hj' : p ≤ j) (ha : 16*a ≤ 2^j) :
    2^j*(fresh (spikes P ρ p) j).card ≤ P.card := by
  rcases (fresh (spikes P ρ p) j).eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  have h₁ : 2^(6*p*(j+1)) ≤ P.card := by
    by_contra h
    simp [spikes,h] at hx
  have h₂ : 2^(6*p*j) ≤ P.card :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left (6*p) (Nat.le_succ j))).trans h₁
  have hi := late_rate hp hj hj' h₂
  have hi' := late_rate hp (by omega) (by omega) h₁
  have hhi : 16*a ≤ 2^rate P.card (j+1) :=
    ha.trans (Nat.pow_le_pow_right (by decide) ((Nat.le_succ j).trans hi'))
  rw [spikes,ite_eq_left h₁] at hx
  rw [spikes,ite_eq_left h₂] at hn
  have hnot : 2^rate P.card j*(node P (mesh ρ j) x).card < P.card :=
    lt_of_not_ge fun h => hn (mem_filter.mpr ⟨(mem_filter.mp hx).1,h⟩)
  have hsub : fresh (spikes P ρ p) j ⊆ node P (mesh ρ j) x := by
    refine Subset.trans sdiff_subset ?_
    rw [spikes,ite_eq_left h₁]
    exact pile_inside hs hB hu hq hsmall hb (by omega) hhi hx
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi) (card_le_card hsub)).trans hnot.le

theorem tower_sum (h : ∀ j ≥ J, 2^j*(fresh E j).card ≤ n) (m : ℕ) :
    2^J*(tower E J m).card ≤ 2*n := by
  suffices 2^J*2^m*(tower E J m).card + 2*n ≤ 2*2^m*n by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^m)
    linarith [Nat.zero_le n]
  induction m with
  | zero => simp [tower]
  | succ m ih =>
    have he : tower E J (m+1) = fresh E (J+m) ∪ tower E J m := by
      simp [tower,range_add_one]
    have hc := card_union_le (fresh E (J+m)) (tower E J m)
    have h₁ := h (J+m) (Nat.le_add_right _ _)
    rw [he,pow_succ]
    rw [pow_add] at h₁
    linarith only [ih,h₁,Nat.mul_le_mul_left (2^J*2^m) hc]

theorem tower_contains (he : E J = ∅) (hj : J ≤ j) (hm : j ≤ J+m)
    (hx : x ∈ E j) : x ∈ tower E J m := by
  induction j, hj using Nat.le_induction with
  | base => simp [he] at hx
  | succ j hj ih =>
    by_cases h : x ∈ E j
    · exact ih (by omega) h
    refine mem_biUnion.mpr ⟨j-J,mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_of_le hj]
    exact mem_sdiff.mpr ⟨hx,h⟩

theorem rough_bound (hp : 0 < p)
    (h : ∀ j ≥ J, 2^j*(fresh (spikes P ρ p) j).card ≤ P.card) (hJ : J₀ ≤ J)
    (he : ∀ j, J₀ ≤ j → j ≤ J → pile P ρ j = ∅) :
    2^J*(rough P ρ p J₀).card ≤ 2*P.card := by
  have hh (j) (h₁ : J₀ ≤ j) (h₂ : j ≤ J) : spikes P ρ p j = ∅ := by
    simp [spikes,he j h₁ h₂]
  apply le_trans _ (tower_sum h P.card)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨j,hj,hm⟩ := (mem_filter.mp hx).2
  have h₁ : J ≤ j := le_of_not_gt fun h => by rw [hh _ hj h.le] at hm; exact notMem_empty _ hm
  have h₂ : 2^(6*p*j) ≤ P.card := by
    by_contra h'
    simp [spikes,h'] at hm
  have h₃ : j ≤ 6*p*j := Nat.le_mul_of_pos_left _ (by positivity)
  have h₄ : j ≤ P.card := h₃.trans (Nat.lt_two_pow_self.le.trans h₂)
  exact tower_contains (hh J hJ le_rfl) h₁ (by omega) hm

end Directions.BandGap.Escape28
