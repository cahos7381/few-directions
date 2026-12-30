module

public import Addenda.Configurations.SpanClassTravel

/-!
# The unequal lengths of the two arcs rule out reversed rotations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Span

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise
open Turn.DoubleArc

theorem rotated_index (o : Piece w q e N)
    (h : w^i*w^j∈trim w q e) (hl : i+j<N) : marked q e (i+j) := by
  rw [←pow_add,o.index hl] at h
  exact h

theorem inverse_index (o : Piece w q e N) (hi : marked q e i) (hj : marked q e j)
    (h : w^i*(w⁻¹)^j∈trim w q e) (hl : j< i+2*q) :
    j≤ i ∧ marked q e (i-j) := by
  have ho := o.host
  have hq := o.start
  have := marked_bound hi
  have := marked_bound hj
  obtain ⟨k,hk,hk'⟩ := in_trim.mp h
  have := marked_bound hk
  have he : w^(k+j)=w^i := by
    rw [pow_add,hk',inv_pow,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ o.nz),mul_one]
  have he' := local_inj o.long o.nz (by omega) (by omega) he
  exact ⟨by omega,by rwa [show i-j=k by omega]⟩

theorem Piece.fix (o : Piece w q e N) (hf : (trim w q e).image (c*·)=trim w q e) : c=1 := by
  have hn := o.host
  have hq := o.start
  have hv (i : ℕ) (hi : marked q e i) : c*w^i∈trim w q e :=
    hf ▸ mem_image_of_mem (c*·) (in_trim.mpr ⟨i,hi,rfl⟩)
  have hc : c∈trim w q e := by simpa using hv 0 (by unfold marked;omega)
  obtain ⟨a,ha,rfl⟩ := in_trim.mp hc
  have := marked_bound ha
  have h₁ := rotated_index o (i:=a) (j:=2*q-2)
    (hv _ (by unfold marked;omega)) (by omega)
  have := marked_bound h₁
  have h₂ := rotated_index o (i:=a) (j:=2*q)
    (hv _ (by unfold marked;omega)) (by omega)
  unfold marked at ha h₁ h₂
  rw [show a=0 by omega,pow_zero]

theorem Piece.no_reverse (o : Piece w q e N) (hf : (trim w⁻¹ q e).image (c*·)=trim w q e) :
    False := by
  have hn := o.host
  have hq := o.start
  have hg := o.gap
  have hv (i : ℕ) (hi : marked q e i) : c*(w⁻¹)^i∈trim w q e :=
    hf ▸ mem_image_of_mem (c*·) (in_trim.mpr ⟨i,hi,rfl⟩)
  have hc : c∈trim w q e := by simpa using hv 0 (by unfold marked;omega)
  obtain ⟨a,ha,rfl⟩ := in_trim.mp hc
  obtain ⟨h₁,-⟩ := inverse_index o ha (j:=2*q-2) (by unfold marked;omega)
    (hv _ (by unfold marked;omega)) (by omega)
  obtain ⟨h₂,h₃⟩ := inverse_index o ha (j:=2*q) (by unfold marked;omega)
    (hv _ (by unfold marked;omega)) (by omega)
  have hh := inverse_index o ha (j:=2*(q+e)+1) (by unfold marked;omega)
    (hv _ (by unfold marked;omega)) (by omega)
  unfold marked at ha h₃
  omega

theorem Piece.rotation (o : Piece w q e N) (u : Piece g q e N) (he : 1≤e)
    (ha : (trim w q e).image (c*·)=trim g q e) : w=g ∧ c=1 := by
  rcases o.pin u he ha with h|h
  · subst w;exact ⟨rfl,u.fix ha⟩
  rw [h] at ha
  exact (u.no_reverse ha).elim

theorem trim_inv (hw : ‖w‖=1) :
    (trim w q e).image (Symmetry.reflection 1)=trim w⁻¹ q e := by
  ext x
  rw [mem_image,in_trim]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,hi,rfl⟩ := in_trim.mp hy
    exact ⟨i,hi,by rw [Symmetry.reflection_apply one_ne_zero,one_mul,map_pow,conj_unit hw]⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨_,in_trim.mpr ⟨i,hi,rfl⟩,by
    rw [Symmetry.reflection_apply one_ne_zero,one_mul,map_pow,conj_unit hw]⟩

end Turn.Span

end Directions
