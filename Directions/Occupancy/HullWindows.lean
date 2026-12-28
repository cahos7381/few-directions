module

public import Directions.Occupancy.HullRanks

/-!
# Weighted windows on the boundary of a convex polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Corners

open Grid

variable {S O : Finset ℂ} {p q : ℂ} {i j k L : ℕ} {I : Finset ℕ}

abbrev Key := ℕ × ℕ × ℕ

def weight (L : ℕ) (t : Key) := L-(t.2.1+t.2.2)

def box (m L : ℕ) := range m ×ˢ (range L ×ˢ range L)

def norm2 (L : ℕ) := ∑ i ∈ range L, ∑ j ∈ range L, (L-(i+j))^2

theorem weight_sum (m L : ℕ) :
    ∑ d ∈ box m L, (weight L d)^2 = m*norm2 L := by
  rw [box,sum_product]
  simp only [sum_product,weight,sum_const,card_range,smul_eq_mul,norm2]

namespace Polygon

variable (a : Polygon S)

def Use (p : ℂ) (i : ℕ) := p ≠ a.v i ∧ p ≠ a.v (i+1) ∧ p ≠ a.v (i+2)

instance useDec (p : ℂ) (i : ℕ) : Decidable (a.Use p i) :=
  inferInstanceAs (Decidable (_ ≠ _ ∧ _ ≠ _ ∧ _ ≠ _))

def key (p : ℂ) (i : ℕ) : Key := (a.number p i,a.step p i,a.step p (i+1))

def score (L : ℕ) (p : ℂ) (i : ℕ) := if a.Use p i then weight L (a.key p i) else 0

def valid (O : Finset ℂ) (L i : ℕ) := O.filter fun p => 0 < a.score L p i

def row (O : Finset ℂ) (L i : ℕ) :=
  (a.valid O L i).image fun p => a.key p i

theorem use_of_valid (hp : p ∈ a.valid O L i) : a.Use p i := by
  have := (mem_filter.mp hp).2
  by_contra h
  rw [score,ite_eq_right h] at this
  exact (lt_irrefl _ this)

theorem usable (p : ℂ) (hi : ∀ i ∈ I, i+2 < S.card) :
    I.card ≤ (I.filter (a.Use p)).card + 3 := by
  have h₀ := a.ignore_one I p 0 (fun i h => by have := hi i h;omega)
  let A := I.filter fun i => p ≠ a.v i
  have h₁ := a.ignore_one A p 1 (fun i h => by have := hi i (mem_filter.mp h).1;omega)
  let B := A.filter fun i => p ≠ a.v (i+1)
  have h₂ := a.ignore_one B p 2 (fun i h => hi i (mem_filter.mp (mem_filter.mp h).1).1)
  have he : (B.filter (fun i => p ≠ a.v (i+2))) = I.filter (a.Use p) := by
    ext
    simp only [A,B,Use,mem_filter,and_assoc]
  rw [he] at h₂
  change I.card ≤ A.card + 1 at h₀
  change A.card ≤ B.card + 1 at h₁
  omega

theorem score_budget (hp : p ∈ S) (h₀ : p ≠ a.v 0)
    (hi : ∀ i ∈ I, i+2 < S.card) (L : ℕ) :
    I.card * L + 2*S.card ≤ (∑ i ∈ I, a.score L p i) +
       (3*L + 2*((slopeSet S).card+3)) := by
  let J := I.filter (a.Use p)
  have hh : ∀ i ∈ J, i ∈ a.active p ∧ i+1 ∈ a.active p := by
    intro i h
    obtain ⟨h,hu,hv,hw⟩ := mem_filter.mp h
    have := hi i h
    exact ⟨a.mem_active.mpr ⟨by omega,hu,hv⟩,a.mem_active.mpr ⟨this,hv,hw⟩⟩
  have h₁ : ∑ i ∈ J, a.step p i ≤ ∑ i ∈ a.active p, a.step p i :=
    sum_le_sum_of_subset (fun i h => (hh _ h).1)
  have h₂ : ∑ i ∈ J, a.step p (i+1) ≤ ∑ i ∈ a.active p, a.step p i := by
    rw [←sum_image (g := fun i : ℕ => i+1) (f := a.step p) (s := J)
      (fun _ _ _ _ he => Nat.add_right_cancel he)]
    exact sum_le_sum_of_subset (image_subset_iff.mpr (fun i h => (hh _ h).2))
  have h₃ : J.card * L ≤ ∑ i ∈ J, (a.score L p i+a.step p i+a.step p (i+1)) := by
    rw [←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i h
    rw [score,ite_eq_left (show a.Use p i from (mem_filter.mp h).2),weight,key]
    dsimp
    omega
  rw [sum_add_distrib,sum_add_distrib] at h₃
  have h₄ : ∑ i ∈ J, a.score L p i ≤ ∑ i ∈ I, a.score L p i :=
    sum_le_sum_of_subset (filter_subset ..)
  have h₅ : I.card * L ≤ J.card*L+3*L := by
    rw [←add_mul]
    exact Nat.mul_le_mul_right _ (a.usable p hi)
  have := a.budget hp h₀
  omega

theorem row_sub (ho : O ⊆ S) (hi : i+2 < S.card) :
    a.row O L i ⊆ box (slopeSet S).card L := by
  intro t ht
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  have hu := a.use_of_valid hp
  obtain ⟨hp,hle⟩ := mem_filter.mp hp
  rw [score,ite_eq_left hu,weight,key] at hle
  simp only [key,box,mem_product,mem_range]
  dsimp at hle
  exact ⟨a.number_lt (ho hp) (by omega) hu.1,by omega,by omega⟩

theorem row_inj (ho : O ⊆ S) (hi : i+2 < S.card) :
    Set.InjOn (fun p => a.key p i) ↑(a.valid O L i) := by
  intro p hp q hq he
  have h₁ := (a.use_of_valid hp).1
  have h₂ := (a.use_of_valid hq).1
  have hp := ho (mem_filter.mp hp).1
  have hq := ho (mem_filter.mp hq).1
  have hl : i < S.card := by omega
  have hf := rank_inj (slopeSet S) (a.slope_here hp hl h₁) (a.slope_here hq hl h₂)
    (congrArg Prod.fst he)
  by_contra hn
  exact a.gen.turn_ne (a.mem _ hl) hp hq h₁.symm h₂.symm hn
    (parallel (a.proj hp hl h₁) (a.proj hq hl h₂) hf)

theorem row_sum (ho : O ⊆ S) (hi : i+2 < S.card) (L : ℕ) :
    ∑ t ∈ a.row O L i, weight L t = ∑ p ∈ O, a.score L p i := by
  rw [row,sum_image (a.row_inj ho hi)]
  calc
    _ = ∑ p ∈ a.valid O L i, a.score L p i := by
      apply sum_congr rfl
      intro p hp
      rw [score,ite_eq_left (a.use_of_valid hp)]
    _ = _ := sum_subset (filter_subset ..)
      (fun p hp hn => Nat.eq_zero_of_not_pos (fun h => hn (mem_filter.mpr ⟨hp,h⟩)))

end Polygon

end Corners

end Directions
