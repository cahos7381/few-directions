module

public import Lift30.Background.Structure.BorderFullExists

/-!
# Normalizing the orientation and the smaller of the two polygon gaps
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
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


theorem block_inverse (hg : ‖g‖=1) :
    affineClass (block g p q r)=affineClass (block g⁻¹ p q r) := by
  apply affineClass_eq_iff.mpr
  refine ⟨Symmetry.reflection 1,?_⟩
  ext x
  rw [mem_image,mem_block]
  have hh (i : ℕ) : Symmetry.reflection 1 (g^i)=g⁻¹^i := by
    rw [Symmetry.reflection_apply one_ne_zero,one_mul,map_pow,conj_unit hg]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases mem_block.mp hy with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact .inl ⟨i,hi,(hh i).symm⟩
    exact .inr ⟨i,hi,(hh _).symm⟩
  rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
  · exact ⟨_,mem_block.mpr (.inl ⟨i,hi,rfl⟩),hh _⟩
  exact ⟨_,mem_block.mpr (.inr ⟨i,hi,rfl⟩),hh _⟩

theorem gap_index (hg : ‖g‖=1) (hp : 1≤p) (hs : g^N=1)
    (he : p+q+r+k=N) (hi : i<q) :
    Symmetry.reflection (g^(p-1)) (g^(p+r+i))=g^(p+k+(q-1-i)) := by
  have hh : g^(p-1+N)=g^(p-1) := by rw [pow_add,hs,mul_one]
  rw [←hh,Shapes.flip hg (by omega),show p-1+N-(p+r+i)=p+k+(q-1-i) by omega]

theorem gap_flip (hg : ‖g‖=1) (hp : 1≤p) (hs : g^N=1) (he : p+q+r+k=N) :
    (block g p q r).image (Symmetry.reflection (g^(p-1)))=block g p q k := by
  ext x
  rw [mem_image,mem_block]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases mem_block.mp hy with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact .inl ⟨p-1-i,by omega,(Shapes.flip hg (by omega)).symm⟩
    exact .inr ⟨q-1-i,by omega,(gap_index hg hp hs he hi).symm⟩
  rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
  · exact ⟨_,mem_block.mpr (.inl ⟨p-1-i,by omega,rfl⟩),by
      rw [Shapes.flip hg (by omega),show p-1-(p-1-i)=i by omega]⟩
  exact ⟨_,mem_block.mpr (.inr ⟨q-1-i,by omega,rfl⟩),by
    rw [gap_index hg hp hs he (by omega),show q-1-(q-1-i)=i by omega]⟩

theorem normalize_gap (hN : 3≤N) (hp : 3≤p) (hn : N+2=2*(p+q)) (hr : goodGap p q r)
    (hg : g=base N ∨ g=(base N)⁻¹) :
    ∃ k, 1≤k ∧ k+2≤q ∧ affineClass (block g p q r)=affineClass (block (base N) p q k) := by
  have hh := roots_unit (by omega) (first_root hN)
  have hv : affineClass (block g p q r)=affineClass (block (base N) p q r) := by
    rcases hg with rfl|rfl
    · rfl
    exact (block_inverse hh).symm
  rcases hr with ⟨h,h'⟩|⟨h,h'⟩
  · exact ⟨r,h,h',hv⟩
  exact ⟨N-(p+q+r),by omega,by omega,hv.trans (affineClass_eq_iff.mpr
    ⟨_,gap_flip hh (by omega) (base_prim (by omega : 0<N)).pow_eq_one (by omega)⟩)⟩

end Turn.Margin

end Directions
