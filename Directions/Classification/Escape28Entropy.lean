module

public import Directions.Reduction.BandGapSelect
public import Directions.Occupancy.Coordinates

/-!
# Simultaneous scale selection for point occupations and direction counts

An outer scale pays one unit whenever a truncated occupancy drops.
Within each outer scale, many smaller windows divide the logarithmic
cost of direction growth. The same window works for the entire cloud.
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28

variable {P D : Finset ℂ} {L M H R a : ℕ} {ρ : ℝ}
variable {q : ℕ → ℝ} {t : ℕ → ℕ → ℝ}

theorem total_falls (u : ℕ → ℕ → ℝ) (ha : ∀ j, Antitone (u j))
    (hb : ∀ j, u (j+1) 0 ≤ u j M) (hr : 1 < ρ) (H : ℕ) :
    ρ^(∑ j ∈ range H, (falls (u j) ρ M).card) * u H 0 ≤ u 0 0 := by
  induction H with
  | zero => simp
  | succ H ih =>
    have hr' : 0 < ρ := zero_lt_one.trans hr
    rw [sum_range_succ,pow_add,mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans ih
    exact (mul_le_mul_of_nonneg_left (hb H) (by positivity)).trans (falls_mul (ha H) hr M)

theorem direction_sum (D : Finset ℂ) (ht : ∀ j k, 0 ≤ t j k)
    (ha : ∀ j, Antitone (t j)) (hb : ∀ j, t (j+1) 0 ≤ t j M)
    (hr : 1 < ρ) (hd : (D.card : ℝ) ≤ ρ^R) (H : ℕ) :
    (∑ j ∈ range H, ∑ k ∈ range M, (poor D (sizeAt D (t j)) ρ k).card) ≤ D.card*R := by
  simp_rw [poor_sum]
  rw [sum_comm,← smul_eq_mul]
  apply sum_le_card_nsmul
  intro x hx
  let u := fun j => sizeAt D (t j) x
  have h := total_falls u (fun j => size_anti D (ha j) x)
    (M := M) (fun j => Nat.cast_le.mpr (card_le_card (node_mono D x (hb j)))) hr H
  have h₁ : 1 ≤ u H 0 := by
    have hh : x ∈ node D (t H 0) x := mem_node.mpr ⟨hx, by simpa using ht H 0⟩
    change 1 ≤ ((node D (t H 0) x).card:ℝ)
    exact_mod_cast (show 1 ≤ (node D (t H 0) x).card from card_pos.mpr ⟨x,hh⟩)
  have h₂ : u 0 0 ≤ ρ^R :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hd
  have hr' : 0 < ρ := zero_lt_one.trans hr
  by_contra! hbig
  exact (pow_lt_pow_right₀ hr hbig).not_ge
    ((le_mul_of_one_le_right (by positivity) h₁).trans (h.trans h₂))

def load (P : Finset ℂ) (L : ℕ) (r : ℝ) (x : ℂ) := min (node P r x).card (L+1)

def changes (P : Finset ℂ) (L : ℕ) (q : ℕ → ℝ) (j : ℕ) :=
  P.filter fun x => load P L (q (j+1)) x < load P L (q j) x

theorem load_anti (P : Finset ℂ) (L : ℕ) (hq : Antitone q) (j : ℕ) (x : ℂ) :
    load P L (q (j+1)) x ≤ load P L (q j) x :=
  min_le_min_right _ (card_le_card (node_mono P x (hq (Nat.le_succ j))))

theorem changes_sum (P : Finset ℂ) (L : ℕ) (hq : Antitone q) (H : ℕ) :
    (∑ j ∈ range H, (changes P L q j).card) ≤ P.card*(L+1) := by
  suffices (∑ j ∈ range H, (changes P L q j).card) +
      (∑ x ∈ P, load P L (q H) x) ≤ P.card*(L+1) from (Nat.le_add_right _ _).trans this
  induction H with
  | zero =>
    simp only [range_zero,sum_empty,zero_add]
    exact sum_le_card_nsmul _ _ _ fun _ _ => min_le_right _ _
  | succ H ih =>
    rw [sum_range_succ,add_assoc]
    apply le_trans _ ih
    apply Nat.add_le_add_left
    unfold changes
    rw [count_one,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    split
    · omega
    · exact (zero_add _).le.trans (load_anti P L hq H x)

theorem stable_load {j : ℕ} {r : ℝ} {x : ℂ} (hx : x ∈ P)
    (he : x ∉ changes P L q j) (hr : q (j+1) ≤ r) (hu : r ≤ q j)
    (hl : (node P r x).card ≤ L) : node P r x = node P (q j) x := by
  have hh : load P L (q j) x ≤ load P L (q (j+1)) x :=
    le_of_not_gt (fun h => he (mem_filter.mpr ⟨hx,h⟩))
  have hs := card_le_card (node_mono P x hr)

  apply Finset.eq_of_subset_of_card_le (node_mono _ _ hu)
  unfold load at hh
  omega

theorem simultaneous (P D : Finset ℂ) (hq : Antitone q)
    (ht : ∀ j k, 0 ≤ t j k) (ha : ∀ j, Antitone (t j))
    (hb : ∀ j, t (j+1) 0 ≤ t j M) (hr : 1 < ρ) (hd : (D.card : ℝ) ≤ ρ^R)
    (hh : 0 < H) (hm : 0 < M)
    (hcost : a*(D.card*R + M*(P.card*(L+1))) ≤ H*M*P.card) :
    ∃ j < H, ∃ k < M, a*((poor D (sizeAt D (t j)) ρ k).card +
      (changes P L q j).card) ≤ P.card := by
  have hs := direction_sum D ht ha hb hr hd H
  have hu := changes_sum P L hq H
  by_contra! hn
  have hg : (∑ _ ∈ range H, ∑ _ ∈ range M, P.card) <
      ∑ j ∈ range H, ∑ k ∈ range M, a*((poor D (sizeAt D (t j)) ρ k).card +
      (changes P L q j).card) :=
    sum_lt_sum_of_nonempty ⟨0,mem_range.mpr hh⟩ fun j hj =>
      sum_lt_sum_of_nonempty ⟨0,mem_range.mpr hm⟩ fun k hk =>
        hn j (mem_range.mp hj) k (mem_range.mp hk)
  simp_rw [← mul_sum,sum_add_distrib,sum_const,card_range,smul_eq_mul] at hg
  rw [← mul_sum] at hg
  rw [← mul_assoc] at hg
  exact hg.not_ge ((Nat.mul_le_mul_left a (Nat.add_le_add hs (Nat.mul_le_mul_left M hu))).trans hcost)

end Directions.BandGap.Escape28
