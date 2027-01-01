/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.StripBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Strip

/-! The very same finite spanning set supplies the upper-bound lattice
and linearly independent cheap translations for the lower bound. -/

open IntermediateField Real LocalSize Fibres
variable {A : Finset ℂ} {T : Finset Point} {p z w : Point} {q : ℂ}
variable {V : Finset ℂ}

theorem selection (T : Finset Point) (p z : Point) (V : Finset ℂ) :
    ∃ v : Fin (rank T p z V) → ℂ, (∀ i, v i ∈ scaled T p z V) ∧
      Submodule.span ℚ⟮p.2/z.2⟯ (Set.range v) =
        Submodule.span ℚ⟮p.2/z.2⟯ (scaled T p z V : Set ℂ) ∧
      LinearIndependent ℚ⟮p.2/z.2⟯ v := by
  have := FiniteDimensional.span_of_finite ℚ⟮p.2/z.2⟯ (scaled T p z V).finite_toSet
  exact Submodule.exists_fun_fin_finrank_span_eq _ _

theorem cover (T : Finset Point) (p z : Point) (V : Finset ℂ) :
    ∃ v : Fin (rank T p z V) → ℂ, ∀ g∈family T p z, ∀ t∈V,
      g.2/(g.1*t) ∈ lattice (p.2/z.2) v := by
  obtain ⟨v,_,hb,_⟩ := selection T p z V
  have hx : ∀ x∈scaled T p z V, x∈Submodule.span ℚ⟮p.2/z.2⟯ (Set.range v) :=
    fun _ hx => by rw [hb];exact Submodule.subset_span hx
  obtain ⟨w,hw⟩ := lattice_cover hx
  exact ⟨w,fun _ hg _ ht => hw _ (scaled_mem hg ht)⟩

theorem ChartData.cheap (h : ChartData T p z V) {x : ℂ} (hx : x∈scaled T p z V) :
    ∃ M : ℕ, ∀ A : Finset ℂ, 2≤A.card → Step A (M*excess A T) x := by
  obtain ⟨⟨g,t⟩,hh,rfl⟩ := mem_image.mp hx
  obtain ⟨hg,ht⟩ := mem_product.mp hh
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hg
  have hu := (heightGroup T).mul_mem (ratio_mem_heightGroup h.first hw) (h.group _ ht)
  obtain ⟨M,hm⟩ := MixedRank.action h.ext (heightGroup_inv hu)
  refine ⟨4+2*M,?_⟩
  intro A ha
  have hs := (h.samples_move ha).2 _ (mem_image_of_mem (twist p z) hw)
  change Step _ _ (twist p z w / ((p.2/w.2)*t))
  rw [div_eq_inv_mul]
  exact ((hm A ha).scale hs).mono (by apply le_of_eq;ring)

theorem ChartData.translations (h : ChartData T p z V) :
    ∃ (L : ℕ) (v : Fin (rank T p z V) → ℂ), 1≤L ∧ LinearIndependent ℚ⟮p.2/z.2⟯ v ∧
      ∀ A : Finset ℂ, 2≤A.card → ∀ i, Step A (L*excess A T) (v i) := by
  obtain ⟨v,hv,_,hi⟩ := selection T p z V
  choose m hm using fun i => h.cheap (hv i)
  refine ⟨(∑ i, m i)+1,v,by omega,hi,?_⟩
  intro A ha i
  have he : m i ≤ ∑ j, m j := single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact (hm i A ha).mono (Nat.mul_le_mul_right _ (by omega))

end Strip

end Levels

end ComplexGap

end Directions.Critical
