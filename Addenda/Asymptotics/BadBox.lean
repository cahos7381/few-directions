module

public import Addenda.Asymptotics.BadSupport

/-!
# Three coordinates after choosing the first vertex as the unit
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Tangencies

open Atoms Frequency
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}

structure Frame where
  origin : ℂ
  i : ℂ
  j : ℂ
  l : ℂ
  nz : origin ≠ 0
  ni : i ≠ 0
  nj : j ≠ 0
  nl : l ≠ 0

namespace Frame

variable (F : Frame)

def lattice (a b : ℤ) (k : ℕ) :=
  (Icc a b ×ˢ Icc a b ×ˢ Icc a b).image fun (s,t,r) => (F.i^s*F.j^t*F.l^r)^k

def cube (n k : ℕ) := F.lattice (-n) n k

theorem size (n k) : (F.cube n k).card ≤ (2*n+1)^3 := by
  have hc : (Icc (-(n:ℤ)) n).card = 2*n+1 := by rw [Int.card_Icc];omega
  exact card_image_le.trans (by rw [card_product,card_product,hc];ring_nf;exact le_rfl)

theorem base (n k) : 1 ∈ F.cube n k := by
  refine mem_image.mpr ⟨(0,0,0),?_,by simp⟩
  simp

theorem mul {m n k} (hx : x ∈ F.cube m k) (hy : y ∈ F.cube n k) :
    x*y ∈ F.cube (m+n) k := by
  obtain ⟨⟨d,e,f⟩,hd,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨g,s,t⟩,hg,rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨(d+g,e+s,f+t),?_,?_⟩
  · simp only [mem_product,mem_Icc] at hd hg ⊢
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,by omega,by omega⟩
  dsimp
  rw [zpow_add₀ F.ni,zpow_add₀ F.nj,zpow_add₀ F.nl,←mul_pow]
  congr 1;ring

theorem div (hx : x ∈ F.lattice 0 1 1) (hy : y ∈ F.lattice 0 1 1) (k : ℕ) :
    (x/y)^k ∈ F.cube 1 k := by
  obtain ⟨⟨d,e,f⟩,hd,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨g,s,t⟩,hg,rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨(d-g,e-s,f-t),?_,?_⟩
  · simp only [mem_product,mem_Icc] at hd hg ⊢
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,by omega,by omega⟩
  dsimp
  rw [zpow_sub₀ F.ni,zpow_sub₀ F.nj,zpow_sub₀ F.nl,pow_one,pow_one]
  congr 1
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Frame

end Tangencies

end Trace

end Directions
