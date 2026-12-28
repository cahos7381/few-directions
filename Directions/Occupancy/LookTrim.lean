module

public import Directions.Occupancy.LookLayers

/-!
# Remove records supported by rich lines and control all remaining matches
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners

variable {I : Finset ℕ} {R : ℕ → Finset Key} {n q k T H U : ℕ} {i j : ℕ}

namespace Table

variable (a : Table I R n q)

def kept (H i : ℕ) :=
  R i \ (a.star i (a.dense H)).biUnion (a.lens i)

theorem kept_sub (H i : ℕ) : a.kept H i ⊆ R i := sdiff_subset

theorem remaining (H : ℕ) :
    ∑ i ∈ I, (R i).card ≤ (∑ i ∈ I, (a.kept H i).card) + a.across (a.dense H) := by
  unfold across
  rw [←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let D := (a.star i (a.dense H)).biUnion (a.lens i)
  have hd : R i ⊆ a.kept H i ∪ D := fun t ht =>
    mem_union.mpr ((em (t ∈ D)).symm.imp_left fun h => mem_sdiff.mpr ⟨ht,h⟩)
  exact (card_le_card hd).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))

theorem removal (hh : 0 < H) (hH : H^2 ≤ I.card) :
    H^2*(∑ i ∈ I, (R i).card) ≤
      H^2*(∑ i ∈ I, (a.kept H i).card) + 290*q*I.card^2 := by
  have hh' := a.restricted hh hH (show a.dense H ⊆ a.lines from filter_subset ..)
    (fun _ hl => (mem_filter.mp hl).2)
  have h := (a.remaining H).trans (Nat.add_le_add_left (a.across_cap _) _)
  apply (Nat.mul_le_mul_left (H^2) h).trans
  rw [mul_add,mul_left_comm (H^2) q,mul_comm 290,mul_assoc q]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left q hh') _

theorem shared (hi : i ∈ I) (hj : j ∈ I) (hd : i ≠ j) (H : ℕ) :
    a.kept H i ∩ a.kept H j ⊆
      (a.star i (a.band 1 H)).biUnion (fun l =>
        if ST.Hit l (a.pos j) then a.lens i l else ∅) := by
  obtain ⟨l,hl,h₁,h₂,h₃⟩ := a.joint i hi j hj hd
  intro t ht
  obtain ⟨ht,hu⟩ := mem_inter.mp ht
  obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
  have hb : t ∈ a.lens i l := mem_filter.mpr ⟨ht,h₃ _ (mem_inter.mpr ⟨ht,a.kept_sub _ _ hu⟩)⟩
  have hh : ST.degree a.points l < H := by
    by_contra! hk
    exact hn (mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hk⟩,h₁⟩,hb⟩)
  have hp : 1 ≤ ST.degree a.points l := card_pos.mpr
    ⟨a.pos i,mem_filter.mpr ⟨mem_image_of_mem _ hi,h₁⟩⟩
  exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_filter.mpr ⟨hl,hp,hh⟩,h₁⟩,
    by rw [ite_eq_left h₂];exact hb⟩


theorem common (hi : i ∈ I) (hj : j ∈ I) (H : ℕ) :
    (a.kept H i ∩ a.kept H j).card ≤ (if j=i then n else 0) +
      ∑ l ∈ a.star i (a.band 1 H), if ST.Hit l (a.pos j) then (a.lens i l).card else 0 := by
  by_cases h : j = i
  · rw [ite_eq_left h]
    exact ((card_le_card (inter_subset_left.trans (a.kept_sub ..))).trans
      (a.size _ hi)).trans (Nat.le_add_right ..)
  rw [ite_eq_right h,zero_add]
  apply (card_le_card (a.shared hi hj (Ne.symm h) H)).trans
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro l _
  split_ifs <;> simp

theorem energy_bound (H : ℕ) :
    ∑ i ∈ I, ∑ j ∈ I, (a.kept H i ∩ a.kept H j).card ≤ I.card*n + a.energy (a.band 1 H) := by
  have h (i : ℕ) (hi : i ∈ I) :
      ∑ j ∈ I, (a.kept H i ∩ a.kept H j).card ≤ n +
        ∑ l ∈ a.star i (a.band 1 H), ST.degree a.points l * (a.lens i l).card := by
    apply (sum_le_sum (fun j hj => a.common hi hj H)).trans
    rw [sum_add_distrib,sum_ite_eq' _ i,sum_comm]
    simp only [hi,↓reduceIte]
    apply Nat.add_le_add_left
    apply sum_le_sum
    intro l _
    rw [←sum_filter,sum_const,smul_eq_mul,a.degree]
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  exact le_rfl

theorem box_bound (H : ℕ) {D : Finset Key} (hd : ∀ i ∈ I, R i ⊆ D) :
    (∑ i ∈ I, (a.kept H i).card)^2 ≤ D.card * (I.card*n + a.energy (a.band 1 H)) := by
  have hh := weighted I D (a.kept H) (fun _ => 1)
    (fun i hi => (a.kept_sub ..).trans (hd i hi))
  simp only [sum_const,one_pow,smul_eq_mul,mul_one] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (a.energy_bound H))

include a in
theorem master (hh : 0 < H) (hH : H^2 ≤ I.card) (hk : 0 < k)
    {D : Finset Key} (hd : ∀ i ∈ I, R i ⊆ D) :
    ∃ w, H^2*(∑ i ∈ I, (R i).card) ≤ H^2*w + 290*q*I.card^2 ∧
      k^2*w^2 ≤ D.card *
        (17*H*k^2*I.card*n + 16*I.card*n^2 + 13920*k^3*I.card^2) := by
  refine ⟨_,a.removal hh hH,?_⟩
  apply (Nat.mul_le_mul_left (k^2) (a.box_bound H hd)).trans
  rw [mul_left_comm (k^2) D.card,mul_add]
  apply Nat.mul_le_mul_left
  have h := Nat.mul_le_mul_left (k^2*I.card*n) (show 1 ≤ H from hh)
  linarith only [a.layers hh hH hk,h]

end Table

end Views

end Directions
