module

public import Directions.Occupancy.ViewConic

/-!
# Bounding the number of retained incidences with a variable observer set at each row
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid

variable {P S O A B : Finset ℂ} {i j k L b : ℕ} {I : Finset ℕ} {p q : ℂ}

namespace Board

variable {D : Finset ℝ} (a : Board S P D) {B : ℕ → Finset ℂ}

def Sparse (I : Finset ℕ) (B : ℕ → Finset ℂ) (b : ℕ) :=
  ∀ i ∈ I, ∀ r : Coeff, r ≠ 0 → eval (a.g.v i) r = 0 → (locus (B i) r).card ≤ b

theorem intersections (ho : O ⊆ P) (hs : ∀ i ∈ I, B i ⊆ O)
    (hI : ∀ i ∈ I, i+2 < S.card) (hc : a.Sparse I B b) (hi : i ∈ I) (L : ℕ) :
    ∑ j ∈ I, (a.row (B i) L i ∩ a.row (B j) L j).card ≤
      2*O.card+I.card*b := by
  let f := fun j => (a.row (B i) L i ∩ a.row (B j) L j).card
  let R := fun j => det (a.g.edge i) (a.g.edge j) = 0
  rw [←sum_filter_add_sum_filter_not I R f]
  have ha : (a.row (B i) L i).card ≤ O.card :=
    card_image_le.trans ((card_filter_le ..).trans (card_le_card (hs i hi)))
  refine Nat.add_le_add ?_ ?_
  · exact (sum_le_card_nsmul _ f O.card
      (fun j _ => (card_le_card inter_subset_left).trans ha)).trans
      (Nat.mul_le_mul_right _ (a.g.parallel_le hI hi))
  apply le_trans (b := (I.filter fun j => ¬ R j).card*b) _ (Nat.mul_le_mul_right _ (card_filter_le ..))
  apply sum_le_card_nsmul
  intro j hj
  obtain ⟨hj,hn⟩ := mem_filter.mp hj
  exact a.common ((hs i hi).trans ho) ((hs j hj).trans ho) (hI i hi) (hI j hj) hn L (hc i hi)

def count (I : Finset ℕ) (B : ℕ → Finset ℂ) (L : ℕ) :=
  ∑ i ∈ I, (a.row (B i) L i).card

theorem upper (ho : O ⊆ P) (hs : ∀ i ∈ I, B i ⊆ O)
    (hI : ∀ i ∈ I, i+2 < S.card) (hc : a.Sparse I B b) (hL : 0 < L) :
    (a.count I B L)^2 ≤ D.card * (L*L) * (I.card*(2*O.card + I.card*b)) := by
  have h := weighted I (Corners.box D.card L)
    (fun i => a.row (B i) L i) (fun _ => 1)
    (fun i hi => a.row_sub ((hs i hi).trans ho) (hI i hi) hL)
  simp only [one_pow,sum_const,smul_eq_mul,mul_one,Corners.box,card_product,card_range] at h
  exact h.trans (Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ _
    (fun i hi => a.intersections ho hs hI hc hi L)))

theorem lower (ho : O ⊆ P) (hs : ∀ i ∈ I, B i ⊆ O)
    (hI : ∀ i ∈ I, i+2 < S.card) (hL : 0 < L) :
    ∑ i ∈ I, (B i).card ≤ a.count I B L + O.card * (7+D.card/L*4) := by
  let loss := fun i p => if ¬a.Fits L p i then 1 else 0
  have hm (i) (hi : i ∈ I) :
      (B i).card ≤ (a.row (B i) L i).card + ∑ p ∈ O, loss i p := by
    rw [a.row_card ((hs i hi).trans ho) (hI i hi) L]
    simp only [loss,←sum_filter,sum_const,smul_eq_mul,mul_one]
    rw [←card_filter_add_card_filter_not (s := B i) (fun p => a.Fits L p i)]
    exact Nat.add_le_add_left (card_le_card (filter_subset_filter _ (hs i hi))) _
  have h := sum_le_sum hm
  rw [sum_add_distrib] at h
  apply h.trans
  apply Nat.add_le_add (le_refl _)
  rw [sum_comm]
  apply sum_le_card_nsmul
  intro p hp
  simp only [loss,←sum_filter,sum_const,smul_eq_mul,mul_one]
  exact a.few_losses (ho hp) hI hL

end Board

theorem Scene.upper {R : Finset ℝ} (a : Scene S P R) {B : ℕ → Finset ℂ} (ho : O ⊆ P) (hs : ∀ i ∈ I, B i ⊆ O)
    (hI : ∀ i ∈ I, i+2 < S.card) (hc : a.Sparse I B b) (hL : 0 < L) :
    (a.count I B L)^2 ≤ R.card * (L*L) * (I.card*(2*O.card + I.card*b)) :=
  a.toBoard.upper ho hs hI hc hL

theorem Scene.lower {R : Finset ℝ} (a : Scene S P R) {B : ℕ → Finset ℂ} (ho : O ⊆ P) (hs : ∀ i ∈ I, B i ⊆ O)
    (hI : ∀ i ∈ I, i+2 < S.card) (hL : 0 < L) :
    ∑ i ∈ I, (B i).card ≤ a.count I B L + O.card * (7+R.card/L*4) :=
  a.toBoard.lower ho hs hI hL

end Views

end Directions
