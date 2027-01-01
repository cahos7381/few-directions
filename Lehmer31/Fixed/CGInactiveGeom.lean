/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGDirections
public import Lehmer31.Fixed.CGEasy

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The chart of a fixed exceptional off-line configuration. -/

namespace ComplexGap

namespace Inactive

variable {T : Finset Point} {p z : Point} {A : Finset ℂ} {n H : ℕ}

def images (A : Finset ℂ) (T : Finset Point) (p : Point) :=
  (T.image (chart p)).biUnion fun g => A.image (act g)

theorem chart_inactive (he : ∀ z∈T,z.2≠0) (hT : ¬Admissible T) :
    ∃ p : Point, p.2≠0 ∧
      ((∀ g∈T.image (chart p), ∃ m : ℕ, 0<m ∧ g.1^m=1) ∨
       ∀ g∈T.image (chart p), ∀ h∈T.image (chart p), g.1*h.2+g.2 = h.1*g.2+h.2) := by
  by_cases h : T.Nonempty
  · obtain ⟨p,hp⟩ := h
    refine ⟨p,he p hp,?_⟩
    by_cases hx : ∃ z∈T, Infinite (p.2/z.2)
    · obtain ⟨z,hz,hu⟩ := hx
      right
      intro g hg w hw
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
      have hd : determinant p a b = 0 := by
        by_contra hn
        exact hT ⟨he,⟨p,hp,z,hz,hu⟩,⟨p,hp,a,ha,b,hb,hn⟩⟩
      have h₀ := bracket_formula p a b (he a ha) (he b hb)
      rw [hd,mul_zero,zero_div,bracket] at h₀
      linear_combination h₀
    left
    intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    by_contra! hn
    exact hx ⟨z,hz,hn⟩
  rw [not_nonempty_iff_eq_empty.mp h]
  exact ⟨(0,1),one_ne_zero,Or.inl (by simp)⟩

theorem crossing (hp : p.2≠0) (hz : z∈T) (hn : z.2≠0) {x : ℂ} (hx : x∈A) :
    slope z (x,0) ∈ (images A T p).image (label p) := by
  refine mem_image.mpr ⟨_,mem_biUnion.mpr
    ⟨_,mem_image_of_mem (chart p) hz,mem_image_of_mem _ hx⟩,?_⟩
  simp only [slope,hn,ite_false,sub_zero,label,act,chart,Option.some.injEq]
  field_simp
  ring

theorem flip (z w : Point) : slope z w = slope w z := by
  by_cases h : z.2 = w.2
  · simp [slope,h]
  simp only [slope,h,Ne.symm h,ite_false]
  rw [←neg_sub z.1 w.1,←neg_sub w.2 z.2,neg_div_neg_eq]

theorem cover (A : Finset ℂ) (hp : p.2≠0) (he : ∀ z∈T,z.2≠0) :
    directions (scene A T) ⊆ insert none ((images A T p).image (label p) ∪ directions T) := by
  intro t ht
  obtain ⟨⟨z,w⟩,hz,rfl⟩ := mem_image.mp ht
  obtain ⟨hz,hw,hn⟩ := mem_offDiag.mp hz
  change slope z w ∈ _
  rcases mem_union.mp hz with hz|hz <;> rcases mem_union.mp hw with hw|hw
  · obtain ⟨x,_,hx⟩ := mem_image.mp hz
    obtain ⟨y,_,hy⟩ := mem_image.mp hw
    change (x,(0:ℂ))=z at hx
    change (y,(0:ℂ))=w at hy
    subst z w
    simp [slope]
  · obtain ⟨x,hx,heq⟩ := mem_image.mp hz
    change (x,(0:ℂ))=z at heq
    subst z
    rw [flip]
    exact mem_insert_of_mem (mem_union_left _ (crossing hp hw (he _ hw) hx))
  · obtain ⟨x,hx,heq⟩ := mem_image.mp hw
    change (x,(0:ℂ))=w at heq
    subst w
    exact mem_insert_of_mem (mem_union_left _ (crossing hp hz (he _ hz) hx))
  exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr
    ⟨(z,w),mem_offDiag.mpr ⟨hz,hw,hn⟩,rfl⟩))

theorem internal (T : Finset Point) : (directions T).card ≤ T.card^2 := by
  have hs : T.offDiag ⊆ T ×ˢ T := by
    intro p hp
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hp
    exact mem_product.mpr ⟨hx,hy⟩
  rw [pow_two,←card_product]
  exact card_image_le.trans (card_le_card hs)

theorem excess_bound (hp : p.2≠0) (he : ∀ z∈T,z.2≠0)
    (ha : n ≤ A.card) (h : (images A T p).card ≤ A.card + H*A.card/n) :
    n * excess A T ≤ (H+T.card^2)*A.card := by
  have hv : (directions (scene A T)).card ≤ A.card+H*A.card/n + T.card^2 + 1 := by
    apply (card_le_card (cover A hp he)).trans
    apply (card_insert_le _ _).trans
    exact Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans h) (internal T))) _
  have hu : excess A T ≤ H*A.card/n + T.card^2 := by
    unfold excess
    generalize H*A.card/n = u at hv ⊢
    omega
  calc
    _ ≤ n * (H*A.card/n + T.card^2) := Nat.mul_le_mul_left _ hu
    _ = n * (H*A.card/n) + T.card^2*n := by ring
    _ ≤ H*A.card + T.card^2*A.card :=
      Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_le_mul_left _ ha)
    _ = _ := by rw [add_mul]

theorem polynomial_examples (he : ∀ z∈T,z.2≠0) (hT : ¬Admissible T) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ n ≤ A.card ∧ A.card ≤ (n+1)^H ∧
        n * excess A T ≤ (H+T.card^2) * A.card := by
  obtain ⟨p,hp,h⟩ := chart_inactive he hT
  obtain ⟨H,hH,hA⟩ := easy_template_marked _ h
  refine ⟨H,hH,?_⟩
  intro n hn
  obtain ⟨A,h₀,h₁,hl,hu,hv⟩ := hA n hn
  exact ⟨A,h₀,h₁,hl,hu,excess_bound hp he hl hv⟩

end Inactive

end ComplexGap

end Directions.Critical
