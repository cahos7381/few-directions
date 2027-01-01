/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.StripChart

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Strip

namespace Spectrum

open GrowthTypes IntermediateField
variable {d m : ℕ} {x : ℂ} {p : Point}

def directions (x : ℂ) (d : ℕ) (i : Fin d) : ℂ :=
  (1-(x^d)⁻¹)*x^(i:ℕ)

theorem component (hx : x≠0) (hp : p.2≠0) (i : Fin d) :
    (reset O (Z x d) p).2 / ((reset O (Z x d) p).1 * x⁻¹^(i:ℕ)) =
      p.1 * directions x d i := by
  simp only [reset,twist,chart,bracket,O,Z,directions,inv_pow]
  field_simp
  ring

theorem span (hx : x≠0) (hm : 0<m) (K : IntermediateField ℚ ℂ) :
    Submodule.span K (scaled (points x d m) O (Z x d) (roots x d) : Set ℂ) =
    Submodule.span K (Set.range (directions x d)) := by
  apply le_antisymm <;> rw [Submodule.span_le]
  · intro u hu
    obtain ⟨⟨g,t⟩,hh,rfl⟩ := mem_image.mp hu
    obtain ⟨hg,ht⟩ := mem_product.mp hh
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    let j : Fin d := ⟨i,mem_range.mp hi⟩
    have he := component hx (external hx p hp) j
    change (reset O (Z x d) p).2 / ((reset O (Z x d) p).1 * x⁻¹^(j:ℕ))∈_
    rw [he]
    have hv : directions x d j ∈ Submodule.span K (Set.range (directions x d)) :=
      Submodule.subset_span (Set.mem_range_self j)
    rcases cases hp with rfl|rfl|⟨l,_,_,rfl⟩
    · rw [show O.1=0 by rfl,zero_mul];exact zero_mem _
    · rw [show (Z x d).1=0 by rfl,zero_mul];exact zero_mem _
    exact (show (l:ℂ)*directions x d j ∈ Submodule.span K (Set.range (directions x d))
      from by rw [←nsmul_eq_mul];exact nsmul_mem hv _)
  rintro _ ⟨i,rfl⟩
  apply Submodule.subset_span
  have hh := scaled_mem (mem_image_of_mem (reset O (Z x d)) (first x d hm)) (rep x i.isLt)
  rw [component hx (show (W x 1).2≠0 from hx) i,
    show (W x 1).1=1 by simp [W],one_mul] at hh
  exact hh

theorem rank_eq (hd : 0<d) (hm : 0<m) (hx : Transcendental ℚ x) :
    rank (points x d m) O (Z x d) (roots x d) = d := by
  have hy : 1-(x^d)⁻¹ ≠ 0 := sub_ne_zero.mpr (fun h => Fibres.trans_infinite hx d hd
    (inv_eq_one.mp h.symm))
  rw [rank,span hx.ne_zero hm,show O.2/(Z x d).2=(x^d)⁻¹ from one_div _]
  exact (finrank_span_eq_card (phases hd hx hy)).trans (Fintype.card_fin _)


end Spectrum

end Strip

end Levels

end ComplexGap

end Directions.Critical
