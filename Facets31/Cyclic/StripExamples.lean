/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.StripSpan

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

theorem inv_trans (hx : Transcendental ℚ x) : Transcendental ℚ x⁻¹ := by
  intro h
  exact hx (by simpa using h.inv)

theorem power (hp : p∈points x d m) : ∃ i : ℕ, O.2/p.2 = x⁻¹^i := by
  rcases cases hp with rfl|rfl|⟨_,_,_,rfl⟩
  · exact ⟨0,by simp [O]⟩
  · exact ⟨d,by simp [O,Z]⟩
  exact ⟨1,by simp [O,W]⟩

theorem law (hd : 0<d) (hm : 0<m) (hx : Transcendental ℚ x) :
    Law (points x d m) 1 true := by
  let q := fun _ : Fin 1 => x⁻¹
  have hh : Data (points x d m) O q := by
    refine ⟨origin ..,algebraicIndependent_unique_type_iff.mpr (inv_trans hx),
      fun _ => ⟨W x 1,first x d hm,one_div _⟩,?_⟩
    intro z hz
    obtain ⟨i,hi⟩ := power hz
    rw [hi]
    exact (isAlgebraic_algebraMap (⟨q 0,IntermediateField.subset_adjoin ℚ _
      (Set.mem_range_self (0:Fin 1))⟩ : IntermediateField.adjoin ℚ (Set.range q))).pow i
  apply hh.pure_law (active hd hm hx.ne_zero (Fibres.trans_infinite hx))
  intro z hz
  obtain ⟨i,hi⟩ := power hz
  exact ⟨1,by decide,fun _ => i,by rw [pow_one,Fin.prod_univ_one,zpow_natCast,hi]⟩

theorem coefficient (hd : 0<d) (hm : 0<m) (hx : Transcendental ℚ x) :
    Coefficient (points x d m) d := by
  have hi := Fibres.trans_infinite hx
  have ht : Transcendental ℚ (O.2/(Z x d).2) := by
    rw [show O.2/(Z x d).2=(x^d)⁻¹ from one_div _]
    exact inv_trans (hx.pow hd)
  have he := (data hd hm hx.ne_zero hi).transcendental
    (not_flat (active hd hm hx.ne_zero hi)) ht
  rw [rank_eq hd hm hx] at he
  exact he


end Spectrum

end Strip

end Levels

end ComplexGap

end Directions.Critical
