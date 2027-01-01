/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.AffineBoundary
public import Critical31.Spokes.CentrexDet

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! A planar direction bound produces a large one-dimensional image.
We count ordered collisions, including all pairs on a multiple line. -/

variable {S : Finset ℂ}

theorem three_points (hnc : ¬Collinear ℝ (S : Set ℂ)) : 3 ≤ S.card := by
  obtain ⟨x,hx⟩ : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,coe_empty] at hnc
    exact hnc (collinear_empty _ _)
  obtain ⟨y,hy,hxy⟩ : ∃ y∈S, x≠y := by
    by_contra! hh
    apply hnc
    exact (collinear_pair ℝ x x).subset fun y hy => Or.inl (hh _ hy).symm
  by_contra hn
  apply hnc
  apply (collinear_pair ℝ x y).subset
  intro z hz
  by_cases ha : z=x
  · exact Or.inl ha
  by_cases hb : z=y
  · exact Or.inr (Set.mem_singleton_iff.mpr hb)
  exact (hn (two_lt_card.mpr ⟨x,hx,y,hy,z,hz,hxy,Ne.symm ha,Ne.symm hb⟩)).elim

def bundle (S : Finset ℂ) (d : ℂ) :=
  S.offDiag.filter fun p => code (p.1-p.2) = d

theorem sparse (hnc : ¬Collinear ℝ (S : Set ℂ)) :
    ∃ d∈codes S, (bundle S d).card ≤ S.card - (if S.card = 4 then 1 else 0) := by
  have hu := jamison_ungar hnc
  rw [card_lines] at hu
  have hn := three_points hnc
  have hp : (codes S).Nonempty := card_pos.mp (by omega)
  have hs : S.offDiag.card = ∑ d∈codes S, (bundle S d).card :=
    card_eq_sum_card_fiberwise (f := fun p : ℂ × ℂ => code (p.1-p.2))
      (fun _ h => mem_image_of_mem _ h)
  apply exists_le_of_sum_le (g := fun _ => S.card - (if S.card = 4 then 1 else 0)) hp
  rw [←hs,offDiag_card,sum_const,smul_eq_mul]
  by_cases h4 : S.card = 4
  · simp only [h4,ite_true] at hu ⊢
    omega
  rw [ite_eq_right h4,Nat.sub_zero,←Nat.sub_one_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem double_count (S : Finset ℂ) (f : ℂ → ℝ) :
    2*S.card ≤ (S.offDiag.filter fun p => f p.1 = f p.2).card + 2*(S.image f).card := by
  let H := S.offDiag.filter fun p => f p.1=f p.2
  let T := S.image f
  let B (b : ℝ) := S.filter fun z => f z = b
  have hs : S.card = ∑ b∈T, (B b).card :=
    card_eq_sum_card_fiberwise (f:=f) (fun _ h => mem_image_of_mem _ h)
  have he (b : ℝ) : H.filter (fun p => f p.1 = b) = (B b).offDiag := by
    ext p
    simp only [H,B,mem_filter,mem_offDiag]
    constructor
    · rintro ⟨⟨⟨hx,hy,hn⟩,eq⟩,h⟩
      exact ⟨⟨hx,h⟩,⟨hy,eq.symm.trans h⟩,hn⟩
    rintro ⟨⟨hx,h⟩,⟨hy,h'⟩,hn⟩
    exact ⟨⟨⟨hx,hy,hn⟩,h.trans h'.symm⟩,h⟩
  have hu : H.card = ∑ b∈T, (B b).offDiag.card := by
    simp_rw [←he]
    exact card_eq_sum_card_fiberwise (f := fun p : ℂ × ℂ => f p.1)
      (fun _ hp => mem_image_of_mem _ (mem_offDiag.mp (mem_filter.mp hp).1).1)
  change 2*S.card ≤ H.card + 2*T.card
  rw [hs,hu,Finset.mul_sum,mul_comm 2 T.card,←smul_eq_mul,←sum_const,←sum_add_distrib]
  apply sum_le_sum
  intro b _
  rw [offDiag_card]
  have h : ∀ n : ℕ, 2*n ≤ n*n - n + 2 := by
    intro n
    by_cases h : n≤1
    · omega
    have hf : (n-2)*(n-1)+3*n = n*n+2 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤n by omega)
      simp only [Nat.add_sub_cancel_left,show 2+k-1=k+1 by omega]
      ring
    omega
  exact h _

theorem large_image (hnc : ¬Collinear ℝ (S : Set ℂ)) :
    ∃ u∈S, ∃ v∈S, u ≠ v ∧ ∀ f : ℂ → ℝ,
      (∀ x∈S, ∀ y∈S, f x = f y → det (x-y) (u-v) = 0) →
      S.card ≤ 3*((S.image f).card - 1) := by
  obtain ⟨d,hd,hu⟩ := sparse hnc
  obtain ⟨u,hu',v,hv,hn,rfl⟩ := mem_codes.mp hd
  refine ⟨u,hu',v,hv,hn,?_⟩
  intro f hf
  have hs : (S.offDiag.filter fun p => f p.1 = f p.2) ⊆ bundle S (code (u-v)) := by
    intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hm
    exact mem_filter.mpr ⟨hm,(code_eq_iff_det (sub_ne_zero.mpr h₃)
      (sub_ne_zero.mpr hn)).mpr (hf p.1 h₁ p.2 h₂ he)⟩
  have h := (double_count S f).trans (Nat.add_le_add_right ((card_le_card hs).trans hu) _)
  have := three_points hnc
  split_ifs at h <;> omega

end Boundary

end Directions.Critical
