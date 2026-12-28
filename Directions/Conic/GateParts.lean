module

public import Directions.Conic.GateSwap

/-!
# Internal and cross partners have opposite signs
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


theorem same_part (hd : Distinct (g^2) (p+q-1)) (hg : g≠0) (_hp : 0<p) (hq : 0<q)
    (hl : p≤q+1) (hr : r<p+q-1) :
    part g (g^r) p q=teeth p r := by
  rw [←tally_power hd.weaken hg (by omega : p≤p+q-1) (by omega) hr,part,tally]
  congr 1
  apply filter_congr
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
  constructor
  · rintro ⟨y,hy,hn,he⟩
    rcases mem_twinSet.mp hy with h|⟨j,hj,rfl⟩
    · exact ⟨_,mem_arc.mpr h,hn,he⟩
    rw [mul_left_comm,←pow_add] at he
    exact (hd.sign hg hr (by omega) he.symm).elim
  rintro ⟨y,hy,hn,he⟩
  exact ⟨_,mem_twinSet.mpr (.inl (mem_arc.mp hy)),hn,he⟩

theorem other_part (hd : Distinct (g^2) (p+q-1)) (hg : g≠0) (_hp : 0<p) (hq : 0<q)
    (hl : p≤q+1) (hr : r<p+q-1) :
    part g (-1*g^r) p q=width p q r := by
  have he : (arc g p).filter (pairedAt (twinSet g (-1) p q) (-1*g^r))=
      (crossIdx p q r).image fun i => g^i := by
    ext x
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hx,y,hy,hn,ha⟩
      obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
      rcases mem_twinSet.mp hy with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
      · have hv : i≠j := fun e => hn (by rw [e])
        rw [←pow_add] at ha
        exact (hd.sign hg (by omega) hr ha).elim
      rw [mul_left_comm,←pow_add] at ha
      have hh := hd.weaken.inj hg (by omega) hr (mul_left_cancel₀ (neg_ne_zero.mpr one_ne_zero) ha)
      exact ⟨i,mem_crossIdx.mpr ⟨hi,j,hj,hh⟩,rfl⟩
    rintro ⟨i,hi,rfl⟩
    obtain ⟨hi',j,hj,rfl⟩ := mem_crossIdx.mp hi
    exact ⟨mem_arc.mpr ⟨i,hi',rfl⟩,_,mem_twinSet.mpr (.inr ⟨j,hj,rfl⟩),
      hd.sign hg (by omega) (by omega),by rw [pow_add,mul_left_comm]⟩
  rw [part,he,count_power hd.weaken hg (fun _ hi => by have := (mem_crossIdx.mp hi).1;omega),cross_size]

end Turn.Shapes

end Directions
