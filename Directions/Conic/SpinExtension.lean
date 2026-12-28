module

public import Directions.Conic.SpinRetain

/-!
# Recovering the enclosing polygon and its full direction order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}
variable {R B : Finset ℕ} {b₀ a₀ : ℂ × ℂ} {H J : ℕ}
variable {σ : ℂ → ℕ}

theorem same_codes (hp : P⊆Q) (he : (lines P).card=(lines Q).card) :
    codes P=codes Q := by
  rw [card_lines,card_lines] at he
  exact eq_of_subset_of_card_le (codes_mono hp) he.ge

theorem regular_super (hP : Regular P) (hg : General Q) (he : codes P=codes Q) :
    Regular Q := by
  refine ⟨hg,?_⟩
  intro x hx y hy hxy
  by_contra hn
  have h : -1∈codes P := by
    have hc := code_sub_mem hx hy hn
    rw [←he,(code_eq_neg_one_iff (sub_ne_zero.mpr hn)).mpr (by rw [sub_re,hxy,sub_self])] at hc
    exact hc
  obtain ⟨u,hu,v,hv,hn,he⟩ := mem_codes.mp h
  have hs := hP.fan_edge (show Edge P (tick P v u) v u from ⟨hv,hu,hn.symm,rfl⟩)
  exact wrap_not_vertical _ (hs.trans he)

theorem full_extension (hP : Regular P) (hn : 5≤P.card) (hm : (lines P).card=m)
    (hf : FitsOrder P m) :
    ∃ Q, Regular Q ∧ P⊆Q ∧ Q.card=m ∧ (lines Q).card=Q.card ∧ slopeSet P=slopeSet Q := by
  have hh := n_lower hP (by omega)
  have hv : 0<m := by omega
  obtain ⟨F,hF⟩ := hf
  let Q := (roots m).image F.symm
  have he : Q.image F=roots m := change_affine _ _
  have hc : Q.card=m := by rw [←card_image_of_injective _ F.injective,he,card_roots hv]
  have hs : P⊆Q := fun x hx => mem_image.mpr ⟨_,hF (mem_image_of_mem F hx),F.symm_apply_apply x⟩
  obtain ⟨hg,hd,-⟩ := dense_polygon hv (by omega : m+2<2*Q.card) he.subset
  have ht := same_codes hs (hm.trans hd.symm)
  exact ⟨Q,regular_super hP hg ht,hs,hc,hd.trans hc.symm,by rw [slopeSet,slopeSet,ht]⟩

end Turn

end Directions
