module

public import Lift30.Background.Structure.BorderTypePin

/-!
# The parity-dependent sign in the shifted affine class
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
open Real (pi)


theorem staggered_inv (hg : ‖g‖=1) :
    affineClass (staggered g q)=affineClass (staggered g⁻¹ q) := by
  apply affineClass_eq_iff.mpr
  refine ⟨Symmetry.reflection 1,?_⟩
  ext x
  rw [mem_image,staggered,staggered,mem_twinSet]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases mem_twinSet.mp hy with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact .inl ⟨i,hi,by rw [Symmetry.reflection_apply one_ne_zero,one_mul,map_pow,conj_unit hg]⟩
    exact .inr ⟨i,hi,by rw [Symmetry.reflection_apply one_ne_zero,one_mul,map_mul,map_neg,map_pow,conj_unit hg]⟩
  rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
  · exact ⟨_,mem_twinSet.mpr (.inl ⟨i,hi,rfl⟩),by
      rw [Symmetry.reflection_apply one_ne_zero,one_mul,map_pow,conj_unit hg]⟩
  exact ⟨_,mem_twinSet.mpr (.inr ⟨i,hi,rfl⟩),by
    rw [Symmetry.reflection_apply one_ne_zero,one_mul,map_mul,map_neg,map_pow,conj_unit hg]⟩

theorem staggered_lift (hw : ‖w‖=1) (hg : ‖g‖=1) (hq : 3≤q) (hd : Distinct (g^2) (2*q))
    (he : w^2=g^2) :
    affineClass (staggered w q)=affineClass (staggered g q) ↔ w=g ∨ (Even q ∧ w= -g) := by
  constructor
  · intro h
    obtain ⟨F,hF⟩ := affineClass_eq_iff.mp h
    have ht := (staggered_pins hw hg hq hd he hF).1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h'|h'
    · exact .inl h'
    refine .inr ⟨?_,h'⟩
    by_contra hv
    rw [h',(Nat.not_even_iff_odd.mp hv).neg_pow] at ht
    exact pow_ne_zero q (unit_ne hg) (by linear_combination (norm:=ring) (-1/2:ℂ)*ht)
  rintro (rfl|⟨ha,rfl⟩)
  · rfl
  have hs : staggered (-g) q=staggered g q := by
    ext x
    rw [staggered_mem (by omega),staggered_mem (by omega),ha.neg_pow,neg_sq]
  rw [hs]

theorem staggered_class (hw : ‖w‖=1) (hg : ‖g‖=1) (hq : 3≤q)
    (hv : Distinct (w^2) (2*q)) (hd : Distinct (g^2) (2*q)) :
    affineClass (staggered w q)=affineClass (staggered g q) ↔
      w=g ∨ w=g⁻¹ ∨ (Even q ∧ (w= -g ∨ w= -(g⁻¹))) := by
  have hh : Distinct (g⁻¹^2) (2*q) := by rw [inv_pow];exact hd.inv
  have hi : ‖g⁻¹‖=1 := by rw [norm_inv,hg,inv_one]
  constructor
  · intro h
    have hc : 5≤(staggered w q).card := by rw [staggered_count hw hq hv];omega
    have he := step_power (e:=2) (n:=q+1) (by omega) (w:=w^2) (g:=g^2)
      (by rw [norm_pow,hw,one_pow]) (by rw [norm_pow,hg,one_pow])
      (by rw [show 2*(q+1)-2=2*q by omega];exact hd)
      (by rw [show 2*(q+1)-2=2*q by omega];exact hv)
      (staggered_unit hw) (staggered_unit hg) hc
      (staggered_square (by omega)) (staggered_square (by omega)) h
    rcases he with he|he
    · rcases (staggered_lift hw hg hq hd he).mp h with he|⟨ho,he⟩
      · exact .inl he
      exact .inr (.inr ⟨ho,.inl he⟩)
    rw [←inv_pow] at he
    rcases (staggered_lift hw hi hq hh he).mp (h.trans (staggered_inv hg)) with he|⟨ho,he⟩
    · exact .inr (.inl he)
    exact .inr (.inr ⟨ho,.inr he⟩)
  rintro (rfl|rfl|⟨ho,rfl|rfl⟩)
  · rfl
  · exact (staggered_inv hg).symm
  · exact (staggered_lift hw hg hq hd (neg_sq g)).mpr (.inr ⟨ho,rfl⟩)
  exact ((staggered_lift hw hi hq hh (neg_sq _)).mpr (.inr ⟨ho,rfl⟩)).trans (staggered_inv hg).symm

end Turn.Margin

end Directions
