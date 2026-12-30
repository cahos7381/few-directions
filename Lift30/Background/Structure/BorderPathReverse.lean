module

public import Lift30.Background.Structure.BorderPathAlign

/-!
# Normalizing the two possible displacements in the odd case
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
theorem invert_flip (hg : ‖g‖=1) (hc : ‖c‖=1) (hi : i<q) :
    Symmetry.reflection (g^q) (c*g^i)=(c⁻¹*g)*g^(q-1-i) := by
  have he : conj c=c⁻¹ := eq_inv_of_mul_eq_one_right (unit_conj hc)
  rw [Symmetry.reflection_apply (pow_ne_zero q (unit_ne hg)),map_mul,he,
    mul_left_comm,←Symmetry.reflection_apply (pow_ne_zero q (unit_ne hg)),Shapes.flip hg (by omega),
    mul_assoc,←pow_succ',show q-1-i+1=q-i by omega]

theorem odd_flip (hg : ‖g‖=1) (hc : ‖c‖=1) :
    (twinSet g c (q+1) q).image (Symmetry.reflection (g^q))=
      twinSet g (c⁻¹*g) (q+1) q := by
  ext x
  rw [mem_image,mem_twinSet]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases mem_twinSet.mp hy with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
    · exact .inl ⟨q-j,by omega,(Shapes.flip hg (by omega)).symm⟩
    exact .inr ⟨q-1-j,by omega,(invert_flip hg hc hj).symm⟩
  rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
  · exact ⟨_,mem_twinSet.mpr (.inl ⟨q-j,by omega,rfl⟩),by
      rw [Shapes.flip hg (by omega),show q-(q-j)=j by omega]⟩
  exact ⟨_,mem_twinSet.mpr (.inr ⟨q-1-j,by omega,rfl⟩),by
    rw [invert_flip hg hc (show q-1-j<q by omega),show q-1-(q-1-j)=j by omega]⟩

def punctured (w : ℂ) (q : ℕ) := twinSet (w^2) (w^3) (q+1) q
def staggered (g : ℂ) (q : ℕ) := twinSet g (-g) q q

theorem punctured_mem :
    x∈punctured w q ↔ ∃ j≤2*q+1, j≠1 ∧ w^j=x := by
  rw [punctured,mem_twinSet]
  constructor
  · rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
    · exact ⟨2*j,by omega,by omega,pow_mul ..⟩
    exact ⟨3+2*j,by omega,by omega,by rw [pow_add,pow_mul]⟩
  rintro ⟨j,hj,hn,rfl⟩
  by_cases h : j%2=0
  · exact .inl ⟨j/2,by omega,by rw [←pow_mul,show 2*(j/2)=j by omega]⟩
  exact .inr ⟨(j-3)/2,by omega,by rw [←pow_mul,←pow_add,show 3+2*((j-3)/2)=j by omega]⟩

theorem punctured_erase (hw : w≠0) (hd : Distinct w (2*q+2)) :
    punctured w q=(arc w (2*q+2)).erase w := by
  ext x
  rw [punctured_mem,mem_erase,mem_arc]
  constructor
  · rintro ⟨j,hi,hn,rfl⟩
    exact ⟨fun e => hn (hd.inj hw (by omega) (by omega : 1<2*q+2) (by rwa [pow_one])),
      _,by omega,rfl⟩
  rintro ⟨hn,j,hj,rfl⟩
  exact ⟨j,by omega,fun e => hn (by rw [e,pow_one]),rfl⟩

theorem Ribbon.even_form (o : Ribbon (P.image F) g c q q) (hq : 3≤q) :
    ∃ L : PlaneMap, P.image L=staggered g q := by
  have hz := o.cnz
  rcases o.offsets hq with ⟨-,h|h⟩|⟨hh,-⟩
  · have ht := (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left (fun he =>
      o.apart (i:=1) (j:=0) (by omega) (by omega) (by rw [he,pow_one,pow_zero,mul_one]))
    exact ⟨F,by rw [staggered,o.runs,ht]⟩
  · have ht := (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left (fun he =>
      o.apart (i:=0) (j:=1) (by omega) (by omega) (by rw [←he,pow_one,pow_zero,mul_inv_cancel₀ hz]))
    refine ⟨F.trans (multiplyBy _ (inv_ne_zero hz)),?_⟩
    have hv := swap_runs (p:=q) (q:=q) (g:=g) hz
    rw [←o.runs,image_image] at hv
    rw [staggered,←ht]
    exact hv
  omega

theorem Ribbon.odd_form (o : Ribbon (P.image F) g c (q+1) q) (hq : 3≤q) :
    ∃ (L : PlaneMap) (w : ℂ), ‖w‖=1 ∧ P.image L=punctured w q := by
  have hz := o.nz
  rcases o.offsets hq with ⟨hh,-⟩|⟨-,h|h⟩
  · omega
  · have ht : (c/g)^2=g := by rw [div_pow,h];field_simp
    have hv : (c/g)^3=c := by rw [show 3=2+1 by decide,pow_succ,ht,mul_div_cancel₀ _ hz]
    exact ⟨F,c/g,by rw [norm_div,o.other,o.gen,div_one],by rw [punctured,ht,hv,o.runs]⟩
  refine ⟨F.trans (Symmetry.reflection (g^q)),c⁻¹,by rw [norm_inv,o.other,inv_one],?_⟩
  have ht : (c⁻¹)^3=c⁻¹*g := by rw [show 3=2+1 by decide,pow_succ',h]
  have hv := odd_flip (q:=q) o.gen o.other
  rw [←o.runs,image_image] at hv
  rw [punctured,h,ht]
  exact hv

end Turn.Margin

end Directions
