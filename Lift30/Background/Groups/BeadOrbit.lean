module

public import Lift30.Background.Groups.BeadKlein

/-!
# Reducing normalized affine classes to three fixed-point counts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Neck

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
def forms (N : ℕ) (δ : ℂ) := (family N δ).image affineClass

theorem forms_eq (hr : 0<r) (hd : 1<d) (ho : Odd d) (hg : IsPrimitiveRoot δ d) :
    forms (2*r*d) δ=(allSlices r).image (fun U => affineClass (make r d δ U)) := by
  ext C
  simp only [forms,mem_image,mem_family,slices_mem,←pair_iff hr hd ho hg]
  constructor
  · rintro ⟨S,f,rfl⟩
    exact ⟨_,f.slice,by rw [f.reconstruct]⟩
  rintro ⟨U,s,rfl⟩
  exact ⟨_,make_pair s hd ho hg,rfl⟩

theorem four (hr : 0<r) (hd : 1<d) (ho : Odd d) (hg : IsPrimitiveRoot δ d)
    (hc : 4≤r*d) :
    (forms (2*r*d) δ).card*4=(allSlices r).card+
      ((allSlices r).filter fun U => U⁻¹=U).card+
      ((allSlices r).filter fun U => -U=U).card+
      ((allSlices r).filter fun U => -U⁻¹=U).card := by
  have h := orbits (allSlices r) univ act (fun U => affineClass (make r d δ U))
    (fun i _ _ h => act_mem i h)
    (fun _ hs _ ht => (make_equiv (slices_mem.mp hs) (slices_mem.mp ht) hd ho hg hc).trans act_iff)
    (fun _ _ i _ => transport i _)
  rw [forms_eq hr hd ho hg]
  rw [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool] at h
  simp only [act,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,ite_true,
    Bool.false_eq_true,ite_false,filter_true] at h
  rw [show 4=2*2 by decide,h]
  omega

theorem count_slices (hr : 0<r) : (allSlices r).card=2^(r-1) := by
  obtain ⟨U,s⟩ : ∃ U, Slice U r :=
    ⟨_,open_choice (Complex.isPrimitiveRoot_exp (2*r) (by omega)) hr⟩
  have he : allSlices r=U.powerset.image (Rim.select U) := by
    ext V
    rw [slices_mem,mem_image]
    constructor
    · intro h
      exact ⟨_,mem_powerset.mpr inter_subset_right,s.induced h⟩
    rintro ⟨T,ht,rfl⟩
    exact s.select (mem_powerset.mp ht)
  have hi : Set.InjOn (Rim.select U) (↑U.powerset) := by
    intro A ha B hb hh
    rw [←s.back (mem_powerset.mp ha),←s.back (mem_powerset.mp hb),hh]
  rw [he,card_image_iff.mpr hi,card_powerset,s.size]

theorem count_inverse (hr : 1<r) : ((allSlices r).filter fun U => U⁻¹=U).card=0 := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro U h
  obtain ⟨hs,he⟩ := mem_filter.mp h
  have s := slices_mem.mp hs
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [s.size];omega)
  exact s.avoid _ hx (he ▸ inv_mem_inv hx)

end Turn.Neck

end Directions
