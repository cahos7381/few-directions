module

public import Directions.Reduction.BandGapBuckets

/-!
# A partition of all long edges with one quadratic budget per direction group
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

variable {P S D W : Finset ℂ} {x y u v z : ℂ} {r s g w : ℝ} {a : ℕ}


variable {T V : Finset ℂ} {d : ℂ} {t B ε : ℝ} {E : ℂ → Finset (ℂ × ℂ)} {M : ℂ → ℝ}

/-- An exact partition of all ordered edges longer than t into groups
centered at actual directions, with chordal error at most r and
a common relative slack ε in their quadratic estimates. -/
structure System (P V : Finset ℂ) (E : ℂ → Finset (ℂ × ℂ)) (M : ℂ → ℝ)
    (t r ε : ℝ) : Prop where
  labels : V ⊆ codes P
  disjoint : (V : Set ℂ).PairwiseDisjoint E
  cover : V.biUnion E = long P t
  angle : ∀ d ∈ V, ∀ e ∈ E d, dist d (code (e.1 - e.2)) ≤ r
  nonneg : ∀ d ∈ V, 0 ≤ M d
  bound : ∀ d ∈ V, ∀ z : ℂ → ℝ, (1 - ε) * form (E d) z ≤ 2 * M d * mass P z

def family (P T : Finset ℂ) (r t : ℝ) (d : ℂ) :=
  edges P (bucket (codes P) T r d) t

theorem bucket_system (hg : General P) (ht : T ⊆ codes P) (hsep : Apart T r)
    (ha : 2 ≤ a) (hr : 0 ≤ r) (hs : 0 < s) (hgap : 0 < g)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, ‖p-q‖ ≤ B)
    (hw : 2 * a * (r * B) ≤ s * g) :
    System P (leaders (codes P) T r) (family P T r (a*g)) (weight P T s a)
      (a*g) (2*r) (a:ℝ)⁻¹ := by
  have hu := center_used ht hsep hr
  refine ⟨leaders_subset ht r,?_,?_,?_,?_,?_⟩
  · intro x hx y hy hne
    apply disjoint_left.mpr
    intro e he he'
    exact disjoint_left.mp (buckets_disjoint (codes P) T r hx hy hne)
      (mem_edges.mp he).2 (mem_edges.mp he').2
  · ext e
    constructor
    · intro he
      obtain ⟨d,_,hd⟩ := mem_biUnion.mp he
      exact (mem_edges.mp hd).1
    · intro he
      obtain ⟨⟨hp,hq,hne⟩,_⟩ := mem_long.mp he
      obtain ⟨d,hd,hmem⟩ := leaders_cover hu (code_sub_mem hp hq hne)
      exact mem_biUnion.mpr ⟨d,hd,mem_edges.mpr ⟨he,hmem⟩⟩
  · intro d _ e he
    have hm := (mem_edges.mp he).2
    by_cases hd : d ∈ T
    · rw [bucket,ite_eq_left hd] at hm
      exact (mem_part.mp hm).2.2
    · rw [bucket,ite_eq_right hd,mem_singleton] at hm
      rw [hm,dist_self]
      positivity
  · intro d _
    unfold weight
    split
    · exact budget_nonneg P s ha d
    · norm_num
  · intro d _ z
    unfold weight family bucket
    by_cases hd : d ∈ T
    · rw [ite_eq_left hd,ite_eq_left hd]
      exact part_bound hg (ht hd) ha hr hs hgap hdiam hw T z
    · rw [ite_eq_right hd,ite_eq_right hd]
      exact single_bound hg ha d (a*g) z

end BandGap

end Directions
