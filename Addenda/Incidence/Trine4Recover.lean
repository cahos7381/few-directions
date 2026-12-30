module

public import Addenda.Incidence.Trine4Shape

/-!
# Recovering a scaled seed from the four twisted equations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine
namespace Four

open Atoms Frequency Tangencies Generic Triple
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' l : ℂ} {J : ℤ} {E : ℂ → ℂ → ℤ} {Z : Finset ℂ} {C : ℂ → ℂ} {ρ : ℂ} {α β γ δ : ℂ}
namespace Shape
variable (g : Layout X Y E 2 C ρ) (F : Shape h X Y E α β γ x y z w)
include g F

theorem recover : ∃ q : ℂ, q ≠ 0 ∧ X = rotate q (seed α β γ) := by
  have o := F.o
  have d := F.q
  have xa := g.others_zero d.hx o.second F.ex o.first o.xy
  have xc := g.others_zero d.hx o.second F.ex o.third o.yz.symm
  have ya := g.others_zero d.hy o.third F.ey o.first o.xz
  have yb := g.others_zero d.hy o.third F.ey o.second o.yz
  have zc := g.third_zero d.hy d.hw d.yw o.third (by rw [F.ey];decide)
    (by rw [F.ew];decide) d.hz d.yz.symm d.zw
  have wb := g.third_zero d.hx d.hz d.xz o.second (by rw [F.ex];decide)
    (by rw [F.ez];decide) d.hw d.xw.symm d.zw.symm
  have za := g.rows z d.hz
  have wa := g.rows w d.hw
  rw [o.list] at za wa
  simp [o.xy,o.xz,o.yz,zc,wb,F.ez,F.ew] at za wa
  replace za : E z α=1 := by omega
  replace wa : E w α=1 := by omega
  have ea := g.eq _ o.first
  have eb := g.eq _ o.second
  have ec := g.eq _ o.third
  rw [d.list] at ea eb ec
  norm_num [d.xy,d.xz,d.xw,d.yz,d.yw,d.zw,xa,xc,ya,yb,zc,wb,za,wa,F.ex,F.ey,F.ez,F.ew] at ea eb ec
  have cy : C y = -C x := by linear_combination (-ea+2*eb+2*ec)/9
  have cd : C z + C w = 0 := by linear_combination (cy-ea)/2
  have cz : C z = C x := by linear_combination (cy+cd-eb)/3
  have cw : C w = -C x := by linear_combination cd-cz
  have hx := g.formula _ d.hx
  have hy := g.formula _ d.hy
  have hz := g.formula _ d.hz
  have hw := g.formula _ d.hw
  simp [dot,o.list,o.xy,o.xz,o.yz,xa,xc,ya,yb,zc,wb,za,wa,F.ex,F.ey,F.ez,F.ew,cy,cz,cw] at hx hy hz hw
  refine ⟨ρ*C x,mul_ne_zero g.scale (unit_ne (g.phase _ d.hx)),?_⟩
  have he : rotate (ρ*C x) (seed α β γ) = {z,x,w,y} := by
    simp only [rotate,seed,image_insert,image_singleton]
    congr 1
    · exact hz.symm
    congr 1
    · nth_rw 2 [hx]
      ring
    congr 1
    · rw [hw]
      ring
    rw [singleton_inj,hy]
    ring
  rw [d.list,he]
  ext i
  simp only [mem_insert,mem_singleton]
  tauto

end Shape

end Four

end Trine

end Trace

end Directions
