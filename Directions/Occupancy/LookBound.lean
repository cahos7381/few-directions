module

public import Directions.Occupancy.LookTable
public import Directions.Occupancy.STRich

/-!
# Counting incidences on the two planes of a table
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

def points := I.image a.pos

def lens (i : ℕ) (l : ℂ) := (R i).filter (fun t => ST.Hit (a.change l) (a.view t))

def star (i : ℕ) (F : Finset ℂ) := F.filter fun l => ST.Hit l (a.pos i)

def across (F : Finset ℂ) := ∑ i ∈ I, ∑ l ∈ a.star i F, (a.lens i l).card

def energy (F : Finset ℂ) := ∑ i ∈ I, ∑ l ∈ a.star i F,
  ST.degree a.points l * (a.lens i l).card

theorem points_card : a.points.card = I.card := card_image_of_injOn a.pos_inj

theorem degree (l : ℂ) :
    ST.degree a.points l = (I.filter fun i => ST.Hit l (a.pos i)).card := by
  simp only [ST.degree,points,filter_image]
  exact card_image_of_injOn (a.pos_inj.mono (coe_subset.mpr (filter_subset ..)))

theorem stars (F : Finset ℂ) : ∑ i ∈ I, (a.star i F).card = ST.inc a.points F := by
  rw [ST.sum_points,points,sum_image a.pos_inj]
  rfl

theorem frequency {F : Finset ℂ} (ht : 0 < T) (hf : F ⊆ a.lines)
    (hs : ∀ l ∈ F, T ≤ ST.degree a.points l) :
    T^2 * ST.inc a.points F ≤ 2*T^2*I.card + 288*I.card^2 := by
  rw [←a.points_card]
  refine ST.rich ht ?_ hs
  intro l hl
  obtain ⟨i,hi,j,hj,hd,hu,hv⟩ := a.two l (hf hl)
  exact ⟨_,mem_image_of_mem a.pos hi,_,mem_image_of_mem a.pos hj,
    fun he => hd (a.pos_inj hi hj he),hu,hv⟩

theorem across_eq {F : Finset ℂ} (hf : F ⊆ a.lines) (hi : i ∈ I) :
    ∑ l ∈ a.star i F, (a.lens i l).card =
      ST.inc ((R i).image a.view) ((a.star i F).image a.change) := by
  have hu : a.star i F ⊆ a.star i a.lines := filter_subset_filter _ hf
  rw [ST.sum_lines,sum_image ((a.change_inj i hi).mono (coe_subset.mpr hu))]
  apply sum_congr rfl
  intro l _
  rw [filter_image]
  exact (card_image_of_injOn ((a.view_inj i hi).mono (coe_subset.mpr (filter_subset ..)))).symm

theorem across_one {F : Finset ℂ} (hf : F ⊆ a.lines) (hi : i ∈ I) (hk : 0 < k) :
    k^2 * (∑ l ∈ a.star i F, (a.lens i l).card) ≤
      (k^2*n+n^2)+3*k^3*(a.star i F).card := by
  have hu : a.star i F ⊆ a.star i a.lines := filter_subset_filter _ hf
  rw [a.across_eq hf hi]
  apply (ST.incidence_dual _ _ hk).trans
  rw [card_image_of_injOn (a.view_inj i hi),
    card_image_of_injOn ((a.change_inj i hi).mono (coe_subset.mpr hu)),add_right_comm]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (a.size _ hi))
    (Nat.pow_le_pow_left (a.size _ hi) _)) _

theorem across_sum {F : Finset ℂ} (hf : F ⊆ a.lines) (hk : 0 < k) :
    k^2 * a.across F ≤ I.card*(k^2*n+n^2) + 3*k^3*ST.inc a.points F := by
  unfold across
  rw [mul_sum]
  apply (sum_le_sum fun i hi => a.across_one hf hi hk).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum,a.stars]


theorem across_cap (F : Finset ℂ) : a.across F ≤ q * ST.inc a.points F := by
  unfold across
  rw [←a.stars,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_comm]
  exact sum_le_card_nsmul _ _ q (fun l _ => a.cap _ hi (a.change l))

theorem energy_cap (F : Finset ℂ) (hu : ∀ l ∈ F, ST.degree a.points l ≤ U) :
    a.energy F ≤ U * a.across F := by
  unfold energy across
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  exact sum_le_sum fun l hl => Nat.mul_le_mul_right _ (hu _ (mem_filter.mp hl).1)

def band (T H : ℕ) :=
  a.lines.filter fun l => T ≤ ST.degree a.points l ∧ ST.degree a.points l < H

def dense (H : ℕ) := a.lines.filter fun l => H ≤ ST.degree a.points l

theorem energy_part (T H U : ℕ) :
    a.energy (a.band T H) ≤ a.energy (a.band T U) + a.energy (a.band U H) := by
  unfold energy
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h₁ : a.star i (a.band T H) ⊆ a.star i (a.band T U) ∪ a.star i (a.band U H) := by
    intro l hl
    simp only [star,band,mem_filter,mem_union] at hl ⊢
    rcases lt_or_ge (ST.degree a.points l) U with h|h
    · exact Or.inl ⟨⟨hl.1.1,hl.1.2.1,h⟩,hl.2⟩
    exact Or.inr ⟨⟨hl.1.1,h,hl.1.2.2⟩,hl.2⟩
  have h₂ : Disjoint (a.star i (a.band T U)) (a.star i (a.band U H)) := by
    refine disjoint_left.mpr fun l hl ht => ?_
    simp only [star,band,mem_filter] at hl ht
    exact hl.1.2.2.not_ge ht.1.2.1
  rw [←sum_union h₂]
  exact sum_le_sum_of_subset h₁

theorem band_small (h : H ≤ T) : a.energy (a.band T H) = 0 := by
  have hm : a.band T H = ∅ := by
    apply eq_empty_of_forall_notMem
    intro l hl
    exact ((mem_filter.mp hl).2.2).not_ge (h.trans (mem_filter.mp hl).2.1)
  simp [hm,energy,star]

end Table

end Views

end Directions
