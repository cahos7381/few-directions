/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Mahler.AQApart

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {q x y : ℂ} {H n i : ℕ}

namespace Height

open MeasureGrowth.Alphabet Complex
variable {L : Type*} [Field L] {α x' y' : L} {K k m a : ℕ}

theorem box_add {J : ℕ} {u v : L} (hu : u∈box K α n) (hv : v∈box J α n) :
    u+v ∈ box (K+J) α n := by
  induction n generalizing u v with
  | zero =>
    simp only [box,mem_singleton] at hu hv ⊢
    rw [hu,hv,add_zero]
  | succ n ih =>
    obtain ⟨i,hi,x,hx,rfl⟩ := mem_box.mp hu
    obtain ⟨j,hj,y,hy,rfl⟩ := mem_box.mp hv
    have he := mem_Icc.mp hi
    have hf := mem_Icc.mp hj
    exact mem_box.mpr ⟨i+j,mem_Icc.mpr (by omega),_,ih hx hy,by push_cast;ring⟩

theorem digit_box (α : L) (hi : i<a) : (i:L)∈box a α 1 := by
  exact mem_box.mpr ⟨i,mem_Icc.mpr (by omega),0,mem_singleton_self _,by simp⟩

theorem perturbations (ha : ∀ i<a, ∀ j<a, i≠j → Apart α (i:L) (j:L)) (m : ℕ) :
    ∃ S : Finset L, S⊆box a α m ∧ S.card=a^m ∧
      ∀ u∈S, ∀ v∈S, u≠v → Apart α u v := by
  induction m with
  | zero =>
    exact ⟨{0},Subset.rfl,by simp,fun u hu v hv he =>
      (he ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim⟩
  | succ m ih =>
    obtain ⟨S,hS,hc,hp⟩ := ih
    let W := range a ×ˢ S
    let f := fun p : ℕ × L => (p.1:L)+α*p.2
    have hs {p r : ℕ × L} (hu : p∈W) (hv : r∈W) (he : p≠r) : Apart α (f p) (f r) := by
      obtain ⟨hi,hx⟩ := mem_product.mp hu
      obtain ⟨hj,hy⟩ := mem_product.mp hv
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      by_cases hh : p.2=r.2
      · have hne : p.1≠r.1 := fun h => he (Prod.ext h hh)
        have ht := (ha _ hi' _ hj' hne).shift (α*r.2)
        unfold f
        rw [hh,add_comm,add_comm (r.1:L)]
        exact ht
      have ht := (hp _ hx _ hy hh).high (digit_box α hi') (digit_box α hj')
      rwa [pow_one] at ht
    refine ⟨W.image f,?_,?_,?_⟩
    · intro z hz
      obtain ⟨⟨i,x⟩,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨hi,hx⟩ := mem_product.mp hp
      exact mem_box.mpr ⟨i,mem_Icc.mpr (by have := mem_range.mp hi;omega),x,hS hx,
        by simp [f]⟩
    · have hi : Set.InjOn f (W:Set (ℕ×L)) :=
        fun _ hu _ hv he => by_contra fun hn => (hs hu hv hn).ne he
      rw [card_image_iff.mpr hi,card_product,card_range,hc,pow_succ']
    intro u hu v hv he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    exact hs hp hr (fun h => he (congrArg f h))

end Height

end ComplexGap


end Directions.Critical
