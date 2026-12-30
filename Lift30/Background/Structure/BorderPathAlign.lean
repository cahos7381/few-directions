module

public import Lift30.Background.Structure.BorderPathSize

/-!
# A union of overlapping runs determines the displacement from its cardinality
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
theorem join_runs (_hp : 2≤p) (hq : 2≤q) (hr : r<2*p-3) (hc : c^2=g^r) :
    innerRun g 1 p ∪ innerRun g c q=tile g g (max (2*p-3) (r+(2*q-3))) := by
  ext x
  rw [mem_union,mem_first,mem_innerRun,mem_tile]
  constructor
  · rintro (⟨i,hi,hk,rfl⟩|⟨i,hi,hk,rfl⟩)
    · exact ⟨i-1,by omega,by rw [←pow_succ',Nat.sub_add_cancel hi]⟩
    exact ⟨r+i-1,by omega,by rw [hc,←pow_add,←pow_succ',Nat.sub_add_cancel (by omega)]⟩
  rintro ⟨i,hi,rfl⟩
  by_cases h : i+1≤2*p-3
  · exact .inl ⟨i+1,by omega,h,pow_succ' ..⟩
  exact .inr ⟨i+1-r,by omega,by omega,by rw [hc,←pow_add,Nat.add_sub_of_le (by omega),pow_succ']⟩

theorem width_forces (h : (innerRun g 1 p ∪ innerRun g c q).card=p+q-1)
    (hp : 2≤p) (hq : 2≤q) (hl : p≤q+1)
    (hg : g≠0) (hd : Distinct g (p+q)) (hr : r<2*p-3) (hc : c^2=g^r) :
    r+q=p+2 := by
  rw [join_runs hp hq hr hc] at h
  have ht : max (2*p-3) (r+(2*q-3)) < p+q := by
    by_contra! he
    have hs : tile g g (p+q) ⊆ tile g g (max (2*p-3) (r+(2*q-3))) := by
      intro x hx
      obtain ⟨i,hi,hv⟩ := mem_tile.mp hx
      exact mem_tile.mpr ⟨i,hi.trans_le he,hv⟩
    have hh := card_le_card hs
    rw [tile_size hd hg hg le_rfl,h] at hh
    omega
  rw [tile_size hd hg hg ht.le] at h
  omega

theorem reverse_width (hg : c≠0) :
    (innerRun g 1 q ∪ innerRun g c⁻¹ p).card=(innerRun g 1 p ∪ innerRun g c q).card := by
  have hh (r : ℕ) (b : ℂ) :
      (innerRun g b r).image ((c⁻¹)^2*·)=innerRun g (c⁻¹*b) r := by
    ext x
    rw [mem_image,mem_innerRun]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i,hi,hl,rfl⟩ := mem_innerRun.mp hy
      exact ⟨i,hi,hl,by rw [mul_pow,mul_assoc]⟩
    rintro ⟨i,hi,hl,rfl⟩
    exact ⟨_,mem_innerRun.mpr ⟨i,hi,hl,rfl⟩,by rw [mul_pow,mul_assoc]⟩
  rw [←card_image_of_injective (innerRun g 1 p ∪ innerRun g c q) (mul_right_injective₀ (pow_ne_zero 2 (inv_ne_zero hg))),
    image_union,hh,hh,mul_one,inv_mul_cancel₀ hg,union_comm]

theorem Ribbon.offsets (o : Ribbon A g c p q) (hq : 3≤q) :
    (p=q ∧ (c^2=g^2 ∨ (c⁻¹)^2=g^2)) ∨
    (p=q+1 ∧ (c^2=g^3 ∨ (c⁻¹)^2=g)) := by
  obtain ⟨i,hi,hl,j,hj,hk,he⟩ := o.meet hq
  have hu := o.lower
  have ht := o.upper
  rcases le_total j i with h|h
  · have hv : c^2=g^(i-j) := by
      apply mul_right_cancel₀ (pow_ne_zero j o.nz)
      rw [←he,←pow_add,Nat.sub_add_cancel h]
    have hh := width_forces (o.width hq) (by omega) (by omega) ht o.nz (o.longer hq)
      (by omega) hv
    by_cases hf : p=q
    · exact Or.inl ⟨hf,Or.inl (hv.trans (by rw [show i-j=2 by omega]))⟩
    exact Or.inr ⟨by omega,Or.inl (hv.trans (by rw [show i-j=3 by omega]))⟩
  have hv : (c⁻¹)^2=g^(j-i) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 o.cnz)
    rw [←mul_pow,mul_inv_cancel₀ o.cnz,one_pow]
    apply mul_right_cancel₀ (pow_ne_zero i o.nz)
    rw [one_mul,mul_assoc,←pow_add,Nat.sub_add_cancel h,he]
  have hm := (reverse_width (g:=g) (q:=q) (p:=p) o.cnz).trans (o.width hq)
  rw [add_comm p] at hm
  have hh := width_forces hm (by omega) (by omega) (by omega) o.nz
    (by rw [add_comm];exact o.longer hq) (by omega) hv
  by_cases hf : p=q
  · exact Or.inl ⟨hf,Or.inr (hv.trans (by rw [show j-i=2 by omega]))⟩
  exact Or.inr ⟨by omega,Or.inr (hv.trans (by rw [show j-i=1 by omega,pow_one]))⟩

end Turn.Margin

end Directions
