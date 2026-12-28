module

public import Directions.Reduction.BandGapSingle

/-!
# Partition labels between grouped and remaining single directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P S D W : Finset ℂ} {x y u v z : ℂ} {r s g w : ℝ} {a : ℕ}


variable {T : Finset ℂ} {d b : ℂ} {t : ℝ}

def leaders (D T : Finset ℂ) (r : ℝ) := T ∪ (D \ used D T r)

def bucket (D T : Finset ℂ) (r : ℝ) (d : ℂ) :=
  if d ∈ T then part D T r d else {d}

def weight (P T : Finset ℂ) (s : ℝ) (a : ℕ) (d : ℂ) : ℝ :=
  if d ∈ T then budget P s a d else 2

theorem leaders_subset (ht : T ⊆ D) (r : ℝ) : leaders D T r ⊆ D :=
  union_subset ht sdiff_subset

theorem leaders_cover (ht : T ⊆ used D T r) (hb : b ∈ D) :
    ∃ d ∈ leaders D T r, b ∈ bucket D T r d := by
  by_cases hu : b ∈ used D T r
  · obtain ⟨d,hd,hb⟩ := mem_biUnion.mp hu
    exact ⟨d,mem_union_left _ hd,by simpa [bucket,hd] using hb⟩
  · have hm : b ∈ leaders D T r := mem_union_right _ (mem_sdiff.mpr ⟨hb,hu⟩)
    have hn : b ∉ T := fun h => hu (ht h)
    exact ⟨b,hm,by simp [bucket,hn]⟩

theorem buckets_disjoint (D T : Finset ℂ) (r : ℝ) :
    ((leaders D T r : Finset ℂ) : Set ℂ).PairwiseDisjoint (bucket D T r) := by
  intro x hx y hy hne
  apply disjoint_left.mpr
  intro z hzx hzy
  by_cases hxt : x ∈ T <;> by_cases hyt : y ∈ T
  · rw [bucket,ite_eq_left hxt] at hzx
    rw [bucket,ite_eq_left hyt] at hzy
    exact disjoint_left.mp (parts_disjoint D T r hxt hyt hne) hzx hzy
  · rw [bucket,ite_eq_left hxt] at hzx
    rw [bucket,ite_eq_right hyt,mem_singleton] at hzy
    subst z
    exact (mem_sdiff.mp ((mem_union.mp hy).resolve_left hyt)).2
      (mem_biUnion.mpr ⟨x,hxt,hzx⟩)
  · rw [bucket,ite_eq_right hxt,mem_singleton] at hzx
    rw [bucket,ite_eq_left hyt] at hzy
    subst z
    exact (mem_sdiff.mp ((mem_union.mp hx).resolve_left hxt)).2
      (mem_biUnion.mpr ⟨y,hyt,hzy⟩)
  · rw [bucket,ite_eq_right hxt,mem_singleton] at hzx
    rw [bucket,ite_eq_right hyt,mem_singleton] at hzy
    exact hne (hzx.symm.trans hzy)

theorem center_used (ht : T ⊆ D) (ha : Apart T r) (hr : 0 ≤ r) :
    T ⊆ used D T r := by
  intro x hx
  exact mem_biUnion.mpr ⟨x,hx,node_part ha hx (mem_node.mpr ⟨ht hx,by simpa using hr⟩)⟩

theorem sum_weight (ht : T ⊆ codes P) (hsep : Apart T r) (hr : 0 ≤ r)
    (s : ℝ) (a : ℕ) :
    ∑ d ∈ leaders (codes P) T r, weight P T s a d =
      cost (codes P) T r s (a:ℝ)⁻¹ := by
  have hdis : Disjoint T (codes P \ used (codes P) T r) := by
    exact disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp hy).2 (center_used ht hsep hr hx)
  have h₁ : ∑ d ∈ T, weight P T s a d = ∑ d ∈ T, budget P s a d :=
    sum_congr rfl fun d hd => ite_eq_left hd
  have h₂ : ∑ d ∈ codes P \ used (codes P) T r, weight P T s a d =
      ∑ _d ∈ codes P \ used (codes P) T r, (2:ℝ) :=
    sum_congr rfl fun _ hd => ite_eq_right (disjoint_left.mp hdis.symm hd)
  rw [leaders,sum_union hdis,h₁,h₂,sum_const,nsmul_eq_mul,add_comm,mul_comm]
  rfl

end BandGap

end Directions
