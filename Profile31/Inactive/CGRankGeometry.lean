/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Inactive.CGRankOrbits

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Transferring lattice bounds to a marked baseline in the complex plane. -/

namespace ComplexGap

namespace Rank

variable {T : Finset Point} {p z w : Point} {U A : Finset ℂ} {c : ℂ}
  {d k : ℕ}

def External (T : Finset Point) := ∀ z∈T,z.2≠0
def Anchor (T : Finset Point) (p : Point) := p.2≠0 ∧ (p∈T ∨ T=∅)
def family (T : Finset Point) (p : Point) := T.image (chart p)

theorem anchor_exists (he : External T) : ∃ p, Anchor T p := by
  by_cases h : T.Nonempty
  · obtain ⟨p,hp⟩ := h
    exact ⟨p,he p hp,Or.inl hp⟩
  exact ⟨(0,1),one_ne_zero,Or.inr (not_nonempty_iff_eq_empty.mp h)⟩

theorem family_ex (he : External T) (hp : Anchor T p) (h : ¬Admissible T) :
    Exceptional (family T p) := by
  constructor
  · intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact div_ne_zero hp.1 (he z hz)
  rcases hp.2 with hp'|hp'
  · by_cases ht : Periodic (family T p)
    · exact Or.inl ht
    unfold Periodic at ht
    push Not at ht
    obtain ⟨g,hg,hi⟩ := ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    right
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have hd : determinant p x y=0 := by
      by_contra hn
      exact h ⟨he,⟨p,hp',z,hz,hi⟩,⟨p,hp',x,hx,y,hy,hn⟩⟩
    rw [bracket_formula _ _ _ (he _ hx) (he _ hy),hd,mul_zero,zero_div]
  left
  simp [Periodic,family,hp']

theorem near_all (he : External T) (hp : Anchor T p) (ha : 2≤A.card) :
    ∀ z∈family T p, Near A (excess A T) (act z) := by
  intro g hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  rcases hp.2 with hp'|hp'
  · exact transversal_near ha he hp' hz
  simp [hp'] at hz

theorem excess_le (he : External T) (hp : Anchor T p) (A : Finset ℂ) :
    excess A T ≤ (outputs (family T p) A).card + T.card^2 - A.card := by
  have hv : (directions (scene A T)).card ≤ (outputs (family T p) A).card + T.card^2 + 1 := by
    apply (card_le_card (Inactive.cover A hp.1 he)).trans
    apply (card_insert_le _ _).trans
    exact Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le (Inactive.internal T))) _
  unfold excess
  omega

/-- Two-sided bounds for the minimum excess. The upper examples contain 0 and 1. -/
structure PowerLaw (T : Finset Point) (d : ℕ) : Prop where
  pos : 0<d
  lower : ∃ C : ℕ, ∀ A : Finset ℂ, 2≤A.card →
    A.card^(d-1) ≤ C * (excess A T)^d
  upper : ∃ C : ℕ, ∀ k : ℕ, 2≤k →
    ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧ (excess A T)^d ≤ C*k^(d-1)

theorem to_power (he : External T) (hp : Anchor T p) (hd : HasOrder (family T p) d) :
    PowerLaw T d := by
  obtain ⟨hd,⟨m,hm⟩,hu⟩ := hd
  obtain ⟨C,hC⟩ := hu (T.card^2)
  refine ⟨hd,⟨m,fun A ha => hm A _ ha (near_all he hp ha)⟩,C,?_⟩
  intro k hk
  obtain ⟨A,h₀,h₁,hA,hb⟩ := hC k hk
  have hv := excess_le he hp A
  rw [hA] at hv
  exact ⟨A,h₀,h₁,hA,(Nat.pow_le_pow_left hv _).trans hb⟩

theorem through_center (he : External T) (hp : Anchor T p)
    (hc : CommonCenter (family T p) c) (hz : z∈T) :
    z.1 = c - z.2*((c-p.1)/p.2) := by
  have hx := hc (chart p z) (mem_image_of_mem _ hz)
  have hn := he _ hz
  have hm := hp.1
  simp only [act,chart] at hx
  field_simp at hx ⊢
  linear_combination -hx

theorem internal_slope (he : External T) (hp : Anchor T p)
    (hc : CommonCenter (family T p) c) (hz : z∈T) (hw : w∈T) (hn : z≠w) :
    slope z w = label p c := by
  have hx := through_center he hp hc hz
  have hy := through_center he hp hc hw
  have hu : z.2≠w.2 := fun h => hn (Prod.ext (by rw [hx,hy,h]) h)
  simp only [slope,hu,ite_false,label,Option.some.injEq]
  rw [hx,hy,div_eq_iff (sub_ne_zero.mpr hu)]
  ring

theorem center_zero (he : External T) (hp : Anchor T p) (hc : CommonCenter (family T p) c)
    (h : Rotations (family T p) U) (ha : Stable U c A) (hm : c∈A ∨ T.card≤1) : excess A T=0 := by
  have hs : directions (scene A T) ⊆ insert none (A.image (label p)) := by
    intro t ht
    rcases mem_insert.mp (Inactive.cover A hp.1 he ht) with rfl|hu
    · exact mem_insert_self _ _
    apply mem_insert_of_mem
    rcases mem_union.mp hu with hu|hu
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      obtain ⟨g,hg,hx⟩ := mem_biUnion.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem _ (stable_map ha h hc hg hy)
    obtain ⟨⟨z,w⟩,hw,rfl⟩ := mem_image.mp hu
    obtain ⟨hz,hw,hn⟩ := mem_offDiag.mp hw
    change slope z w ∈ _
    rw [internal_slope he hp hc hz hw hn]
    exact mem_image_of_mem _ (hm.resolve_right (one_lt_card.mpr ⟨z,hz,w,hw,hn⟩).not_ge)
  have hv := ((card_le_card hs).trans (card_insert_le _ _)).trans
    (Nat.add_le_add_right card_image_le _)
  unfold excess
  omega

end Rank

end ComplexGap

end Directions.Critical
