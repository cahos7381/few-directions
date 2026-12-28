module

public import Directions.Conic.SpinOpposite

/-!
# The within-arc and cross-arc directions are disjoint
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid Phase
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}

theorem paired_codes (hg : IsPrimitiveRoot g (2*h)) (hk : 3≤k) (hh : k≤h) :
    codes (pairedArc g k)=strip g k ∪ arc g (2*k-1) := by
  rw [←arc_codes_of_order hg hk (by omega),←arc_products (g:=g) (by omega : 0<k)]
  have hu : UnitSet (pairedArc g k) := fun _ hx =>
    roots_unit (by omega) (paired_unit hg (by omega) _ hx)
  have hz := arc_unit_of_order (a:=k) hg (by omega)
  have hsub : arc g k⊆pairedArc g k := subset_union_left
  refine Subset.antisymm ?_ (union_subset (codes_mono hsub) ?_)
  · intro z hz'
    obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_codes.mp hz'
    rw [code_chord (hu _ hx) (hu _ hy) hn]
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact mem_union_left _ (by rw [←code_chord (hz _ hx) (hz _ hy) hn]
                                 exact code_sub_mem hx hy hn)
    · obtain ⟨y,hvy,rfl⟩ := mem_image.mp hy
      rw [mul_neg,neg_neg]
      exact mem_union_right _ (mul_mem_mul hx hvy)
    · obtain ⟨x,hvx,rfl⟩ := mem_image.mp hx
      rw [neg_mul,neg_neg]
      exact mem_union_right _ (mul_mem_mul hvx hy)
    obtain ⟨x,hvx,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hvy,rfl⟩ := mem_image.mp hy
    have he := ne_of_apply_ne (fun x : ℂ => -x) hn
    rw [neg_mul_neg,←code_chord (hz _ hvx) (hz _ hvy) he]
    exact mem_union_left _ (code_sub_mem hvx hvy he)
  intro z hz'
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz'
  have hy' : -y∈pairedArc g k := mem_union_right _ (mem_image_of_mem _ hy)
  have hne : x≠-y := by
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_arc.mp hy
    exact power_separate hg (by omega) (by omega)
  exact mem_codes.mpr ⟨_,hsub hx,_,hy',hne,by rw [code_chord (hz _ hx) (hu _ hy') hne,
    mul_neg,neg_neg]⟩

theorem paired_count (hg : IsPrimitiveRoot g (2*h)) (hk : 3≤k) (hh : 2*k-1≤h) :
    (codes (pairedArc g k)).card=2*(2*k)-4 := by
  have hd : Disjoint (strip g k) (arc g (2*k-1)) := by
    apply disjoint_left.mpr
    intro x hx he
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp he
    obtain ⟨j,hj,hj',he⟩ := mem_strip.mp hx
    exact power_separate hg (by omega) (by omega) he.symm
  rw [paired_codes hg hk (by omega),card_union_of_disjoint hd,strip_count hg (by omega),
    size_arc hg (by omega)]
  omega

end Turn

end Directions
