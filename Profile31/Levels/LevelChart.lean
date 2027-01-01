/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Levels.LevelClear
public import Profile31.Levels.LevelRank

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

/-! Affine conjugation with a pair of anchors. -/

open IntermediateField Real LocalSize Fibres
variable {A : Finset ℂ} {T : Finset Point} {p z w : Point} {q : ℂ}

def coord (p z : Point) (x : ℂ) := ((chart p z).1-1)*x+(chart p z).2
def reset (p z w : Point) : Chart := ((chart p w).1,twist p z w)
def family (T : Finset Point) (p z : Point) := T.image (reset p z)

def leakage (T : Finset Point) (p z : Point) (B : Finset ℂ) :=
  (((family T p z).biUnion fun g => B.image (act g)) \ B).card

theorem intertwine (p z w : Point) (x : ℂ) :
    coord p z (act (chart p w) x) = act (reset p z w) (coord p z x) := by
  simp only [coord,act,reset,twist,bracket]
  ring

theorem Base.bij (h : Base T p z) : Function.Bijective (coord p z) :=
  ⟨fun _ _ he => mul_left_cancel₀ (sub_ne_zero.mpr h.diff) (add_right_cancel he),
    onto (sub_ne_zero.mpr h.diff) _⟩

theorem Two.multiplier (h : Two T p z) : ∀ g∈family T p z, g.1=1 ∨ g.1=p.2/z.2 := by
  intro g hg
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hg
  change p.2/w.2=1 ∨ p.2/w.2=p.2/z.2
  rcases h.levels _ hw with he|he
  · exact Or.inl (by rw [he,div_self (h.ext _ h.first)])
  exact Or.inr (by rw [he])

theorem generators (T : Finset Point) (p z : Point) :
    ∃ v : Fin (dim T p z) → ℂ, ∀ g∈family T p z, g.2∈lattice (p.2/z.2) v := by
  obtain ⟨v,_,hb,_⟩ := basis T p z
  have hx : ∀ x∈samples T p z, x∈Submodule.span ℚ⟮p.2/z.2⟯ (Set.range v) :=
    fun _ hx => by rw [hb];exact Submodule.subset_span hx
  obtain ⟨w,hw⟩ := lattice_cover hx
  refine ⟨w,?_⟩
  intro g hg
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
  exact hw _ (mem_image_of_mem (twist p z) hy)

theorem Base.link (h : Base T p z) (A : Finset ℂ) :
    (Inactive.images A T p \ A).card ≤ leakage T p z (A.image (coord p z)) := by
  apply card_le_card_of_injOn (coord p z) _ h.bij.1.injOn
  intro y hy
  obtain ⟨ht,hy⟩ := mem_sdiff.mp hy
  obtain ⟨g,hg,hg'⟩ := mem_biUnion.mp ht
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hg
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hg'
  refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
  · rw [intertwine]
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem (reset p z) hw,
      mem_image_of_mem _ (mem_image_of_mem _ hx)⟩
  intro he
  obtain ⟨a,ha,he⟩ := mem_image.mp he
  exact hy (h.bij.1 he ▸ ha)

end Levels

end ComplexGap

end Directions.Critical
