module

public import Directions.Margin.Sift27Balls

/-!
# Extending the disjoint balls to a partition of all codes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R B : ℝ} {t : ℂ → ℝ} {d e b : ℂ}
def roster (D T : Finset ℂ) (t : ℂ → ℝ) := T ∪ (D \ busy D T t)

def cell (D T : Finset ℂ) (t : ℂ → ℝ) (d : ℂ) :=
  if d ∈ T then innerBall D t d else {d}

def fee (P T : Finset ℂ) (q : ℝ) (t : ℂ → ℝ) (a : ℕ) (d : ℂ) : ℝ :=
  if d ∈ T then budget P (t d/q) a d else 2

theorem roster_subset (ht : T ⊆ D) (t : ℂ → ℝ) : roster D T t ⊆ D :=
  union_subset ht sdiff_subset

theorem roster_cover (ht : T ⊆ busy D T t) (hb : b ∈ D) :
    ∃ d ∈ roster D T t, b ∈ cell D T t d := by
  by_cases hu : b ∈ busy D T t
  · obtain ⟨d,hd,hb⟩ := mem_biUnion.mp hu
    exact ⟨d,mem_union_left _ hd,by simpa [cell,hd] using hb⟩
  · have hm : b ∈ roster D T t := mem_union_right _ (mem_sdiff.mpr ⟨hb,hu⟩)
    have hn : b ∉ T := fun h => hu (ht h)
    exact ⟨b,hm,by simp [cell,hn]⟩

theorem Packing.cells_disjoint (h : Packing D T a q t) :
    ((roster D T t : Finset ℂ) : Set ℂ).PairwiseDisjoint (cell D T t) := by
  intro x hx y hy hne
  apply disjoint_left.mpr
  intro z hzx hzy
  by_cases hxt : x ∈ T <;> by_cases hyt : y ∈ T
  · rw [cell,ite_eq_left hxt] at hzx
    rw [cell,ite_eq_left hyt] at hzy
    exact disjoint_left.mp (h.disjoint hxt hyt hne) hzx hzy
  · rw [cell,ite_eq_left hxt] at hzx
    rw [cell,ite_eq_right hyt,mem_singleton] at hzy
    subst z
    exact (mem_sdiff.mp ((mem_union.mp hy).resolve_left hyt)).2
      (mem_biUnion.mpr ⟨x,hxt,hzx⟩)
  · rw [cell,ite_eq_right hxt,mem_singleton] at hzx
    rw [cell,ite_eq_left hyt] at hzy
    subst z
    exact (mem_sdiff.mp ((mem_union.mp hx).resolve_left hxt)).2
      (mem_biUnion.mpr ⟨y,hyt,hzy⟩)
  · rw [cell,ite_eq_right hxt,mem_singleton] at hzx
    rw [cell,ite_eq_right hyt,mem_singleton] at hzy
    exact hne (hzx.symm.trans hzy)


theorem Packing.sum_fee (h : Packing (codes P) T a q t) :
    (∑ d ∈ roster (codes P) T t, fee P T q t a d) =
      (∑ d ∈ T, budget P (t d/q) a d) +
      2 * (((codes P).card : ℝ) - (busy (codes P) T t).card) := by
  have hdis : Disjoint T (codes P \ busy (codes P) T t) := by
    exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (h.center hx)
  have h₁ : ∑ d ∈ T, fee P T q t a d = ∑ d ∈ T, budget P (t d/q) a d :=
    sum_congr rfl fun _ hd => ite_eq_left hd
  have h₂ : (∑ d ∈ codes P \ busy (codes P) T t, fee P T q t a d) =
      ∑ _d ∈ codes P \ busy (codes P) T t, (2:ℝ) :=
    sum_congr rfl fun _ hd => ite_eq_right (disjoint_left.mp hdis.symm hd)
  rw [roster,sum_union hdis,h₁,h₂,sum_const,nsmul_eq_mul,mul_comm _ (2:ℝ),
    card_sdiff_of_subset (busy_sub ..),Nat.cast_sub (card_le_card (busy_sub ..))]

end Directions.BandGap.Sift
