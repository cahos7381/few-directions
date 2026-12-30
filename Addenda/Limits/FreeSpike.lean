module

public import Addenda.Limits.FreeCorner

/-!
# Each row is the same monomial times a pure positive power
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Generic

open Atoms Frequency Tangencies
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}

def jump (Y : Finset ℂ) (D : ℂ → ℤ) : ℤ := -degree Y D

variable (g : Setup h p Y X r W L) (M : Match X Y L D s)
include g M

theorem flat (hx : x ∈ X) (hy : y ∈ X) (hn : x ≠ y) : pos L x (s y) = D (s y) := by
  have ht : s y ∈ Y := M.bij.mapsTo hy
  have ha : x ∈ layer X L (s y) (D (s y)) true := by
    rw [(g.lonely ht (M.bottom _ ht) hy (M.peak _ hy)).2]
    exact mem_erase.mpr ⟨hn,hx⟩
  exact (mem_filter.mp ha).2

theorem spike (hx : x ∈ X) : pos L x (s x) - D (s x) = jump Y D := by
  rw [jump,degree]
  have he (y) (hy : y ∈ Y.erase (s x)) : pos L x y - D y = 0 := by
    obtain ⟨hn,hy⟩ := mem_erase.mp hy
    obtain ⟨z,hz,rfl⟩ := M.bij.surjOn hy
    exact sub_eq_zero.mpr (flat g M hx hz (fun e => hn (congrArg s e.symm)))
  have h₁ : ∑ y ∈ Y, (pos L x y - D y) = -(∑ y ∈ Y, D y) := by
    rw [sum_sub_distrib,g.degree_zero hx,zero_sub]
  rw [←add_sum_erase _ _ (M.bij.mapsTo hx),sum_eq_zero he,add_zero] at h₁
  exact h₁

theorem jump_pos : 0 < jump Y D := by
  obtain ⟨x,hx⟩ := g.tile.pos
  rw [←spike g M hx]
  exact sub_pos.mpr (M.peak _ hx)

theorem column (hx : x ∈ X) (ht : t ∈ X) (hne : x ≠ t) :
    (∑ y ∈ X.erase t, color Y L y) + color Y L x * ((-2:ℂ)^(jump Y D)-1) = 0 := by
  have hs : s t ∈ Y := M.bij.mapsTo ht
  have ha := M.bottom _ hs
  have hb : s x ∈ Y.erase (s t) := mem_erase.mpr ⟨fun e => hne (M.bij.injOn hx ht e),M.bij.mapsTo hx⟩
  have he := g.test_sum hs ha hb
  have hu : x ∈ X.erase t := mem_erase.mpr ⟨hne,hx⟩
  rw [(g.lonely hs ha ht (M.peak _ ht)).2,←add_sum_erase _ _ hu] at he
  let A := (X.erase t).erase x
  have hv (y) (hy : y ∈ A) :
      (W y:ℂ)*color Y L y*(-2:ℂ)^(pos L y (s x)) = color Y L y*(-2:ℂ)^(D (s x)) := by
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    have hy := (mem_erase.mp hy).2
    rw [flat g M hy hx hne,g.four.2 _ hy,Nat.cast_one,one_mul]
  have hJ : pos L x (s x) = jump Y D + D (s x) := (sub_eq_iff_eq_add.mp (spike g M hx))
  have nz : (-2:ℂ) ≠ 0 := by norm_num
  rw [sum_congr rfl hv,←sum_mul,g.four.2 _ hx,Nat.cast_one,one_mul,hJ,zpow_add₀ nz] at he
  apply mul_right_cancel₀ (zpow_ne_zero (D (s x)) nz)
  rw [←add_sum_erase _ _ hu,zero_mul]
  dsimp only [A] at he
  linear_combination he

end Generic

end Trace

end Directions
