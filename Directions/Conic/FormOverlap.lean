module

public import Directions.Conic.FormThree

/-!
# An overlap forces two adjacent runs with no gap
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem Budget.close (b : Budget R g c p q) (hp : 2≤p) (hq : 2≤q)
    (hc : c=g^(p-1+r)) (hr : 0<r) (hs : r<p) (ht : r<q)
    (hg : g≠0) (hd : Distinct g (2*(p+q)-2)) : r=1 := by
  by_contra he
  have hl : tile g g (2*(p+q)-2)⊆R := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_tile.mp hx
    rw [←pow_succ']
    by_cases h₁ : j+1≤2*p-3
    · exact b.left (mem_first.mpr ⟨j+1,by omega,h₁,rfl⟩)
    by_cases h₂ : j+1<p-1+r+(p+q-1)
    · apply b.middle
      apply mem_tile.mpr
      exact ⟨j+1-(p-1+r),by omega,by rw [hc,←pow_add,show p-1+r+(j+1-(p-1+r))=j+1 by omega]⟩
    apply b.right
    apply mem_innerRun.mpr
    refine ⟨j+1-2*(p-1+r),by omega,by omega,?_⟩
    rw [hc,←pow_mul,←pow_add,show (p-1+r)*2+(j+1-2*(p-1+r))=j+1 by omega]
  have hh := card_le_card hl
  rw [tile_size hd hg hg le_rfl] at hh
  have := b.size
  omega

theorem Model.overlap (o : Model A g c p q)
    (hi : i≤p+q-2) (hj : j≤p+q-2)
    (he : g^i=c*g^j) (ht : j ≤ i+2*q-2) :
    c=g^p ∨ c⁻¹=g^q := by
  have h₁ := o.len
  have h₂ := o.short
  have h₃ := o.lower
  have h₄ := o.upper
  rcases le_total j i with h|h
  · have hv : c=g^(i-j) := by
      apply mul_right_cancel₀ (pow_ne_zero j o.nz)
      rw [←he,←pow_add,Nat.sub_add_cancel h]
    have hu : p ≤ i-j := by
      by_contra! hh
      exact o.apart hh (j:=0) (by omega) (by rw [pow_zero,mul_one,hv])
    have hr := o.budget.close (r:=i-j-p+1) (by omega) h₂
      (by rw [hv,show p-1+(i-j-p+1)=i-j by omega]) (by omega) (by omega) (by omega)
      o.nz (o.long (.inl hv))
    exact .inl (by rwa [show p=i-j by omega])
  have hv : c⁻¹=g^(j-i) := by
    apply mul_left_cancel₀ o.cnz
    rw [mul_inv_cancel₀ o.cnz]
    apply mul_right_cancel₀ (pow_ne_zero i o.nz)
    rw [one_mul,mul_assoc,←pow_add,Nat.sub_add_cancel h,he]
  have hu : q≤j-i := by
    by_contra! hh
    exact o.apart (i:=0) (by omega) hh (by rw [pow_zero,←hv,mul_inv_cancel₀ o.cnz])
  have hr := (o.budget.reverse o.cnz).close (r:=j-i-q+1) h₂ (by omega)
    (by rw [hv,show q-1+(j-i-q+1)=j-i by omega]) (by omega) (by omega) (by omega)
    o.nz (by rw [add_comm q];exact o.long (.inr hv))
  exact .inr (by rwa [show q=j-i by omega])

def Split (g c : ℂ) (p q : ℕ) :=
  Disjoint (tile g c (p+q-1)) (innerRun g 1 p ∪ innerRun g c q)

theorem Model.separate (o : Model A g c p q)
    (h₀ : c≠g^p) (h₁ : c⁻¹≠g^q) : Split g c p q := by
  apply disjoint_left.mpr
  intro x hx he
  obtain ⟨j,hj,rfl⟩ := mem_tile.mp hx
  have := o.len
  have := o.short
  have := o.lower
  have := o.upper
  apply h₁
  apply Or.resolve_left _ h₀
  rcases mem_union.mp he with hh|hh
  · obtain ⟨i,hi,hk,he⟩ := mem_first.mp hh
    exact o.overlap (by omega) (by omega) he (by omega)
  obtain ⟨i,hi,hk,he⟩ := mem_innerRun.mp hh
  rw [pow_two,mul_assoc] at he
  exact o.overlap (by omega) (by omega) (mul_left_cancel₀ o.cnz he.symm) (by omega)

end Turn.Shapes

end Directions
