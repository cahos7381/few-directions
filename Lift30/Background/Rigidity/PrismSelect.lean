module

public import Lift30.Background.Rigidity.PrismAttain

/-!
# Representing all sections of the inverse pairs by a power set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
def select (U V : Finset ℂ) := V ∪ (U \ V)⁻¹

theorem selected : x∈select U V ↔ x∈V ∨ x⁻¹∈U ∧ x⁻¹∉V := by
  rw [select,mem_union,mem_inv',mem_sdiff]

theorem Slice.select (s : Slice U r) (h : V⊆U) : Slice (Rim.select U V) r := by
  have ht : Disjoint V (U \ V)⁻¹ := by
    refine disjoint_left.mpr fun x hx hy => s.avoid x (h hx) ?_
    exact (mem_sdiff.mp (mem_inv'.mp hy)).1
  refine ⟨s.width,?_,?_,?_⟩
  · intro x hx
    rcases selected.mp hx with hx|⟨hx,-⟩
    · exact s.sub (h hx)
    simpa using inverse_side s.width (s.sub hx)
  · intro x hx hy
    rw [selected] at hx
    rw [selected,inv_inv] at hy
    rcases hx with hx|⟨hx,hh⟩ <;> rcases hy with hy|⟨hy,hh'⟩
    · exact s.avoid _ (h hx) (h hy)
    · exact hh' hx
    · exact hh hy
    · exact s.avoid _ hy hx
  rw [Rim.select,card_union_of_disjoint ht,card_inv,add_comm,card_sdiff_add_card_eq_card h,s.size]

theorem Slice.back (s : Slice U r) (h : V⊆U) : Rim.select U V ∩ U=V := by
  ext x
  rw [mem_inter,selected]
  exact ⟨fun ⟨he,hx⟩ => he.resolve_right (fun hv => s.avoid _ hx hv.1),
    fun hx => ⟨.inl hx,h hx⟩⟩

theorem Slice.induced (s : Slice U r) (t : Slice T r) : Rim.select U (T ∩ U)=T := by
  ext x
  simp only [selected,mem_inter]
  constructor
  · rintro (⟨hx,-⟩|⟨hx,hv⟩)
    · exact hx
    have hs : x∈sides r := by simpa using inverse_side s.width (s.sub hx)
    exact (t.pick x hs).resolve_right (fun h => hv ⟨h,hx⟩)
  intro hx
  exact (s.pick _ (t.sub hx)).imp (fun h => ⟨hx,h⟩)
    (fun h => ⟨h,fun hh => t.avoid _ hx hh.1⟩)

end Turn.Rim

end Directions
