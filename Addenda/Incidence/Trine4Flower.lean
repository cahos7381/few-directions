module

public import Addenda.Incidence.Trine4Linear

/-!
# Recovering a triple with one vertex replaced by a unit pair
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

def flower (Y : Finset ℂ) (α : ℂ) := satellites (-α) ∪ Y.erase α

theorem flower_eq (O : Ordered h Y α β γ) :
    flower Y α = {cube*(-α),cube^2*(-α),β,γ} := by
  rw [flower,O.list,erase_insert (by simp [O.xy,O.xz]),satellites]
  ext i
  simp
  tauto

namespace Split
variable (g : Layout X Y E 1 C ρ) (F : Split h X Y E α β γ x y z w)
include g F

theorem recover : ∃ q : ℂ, q ≠ 0 ∧ X = rotate q (flower Y α) := by
  have o := F.o
  have d := F.q
  have xb := g.others_zero d.hx o.first F.ex o.second o.xy.symm
  have xc := g.others_zero d.hx o.first F.ex o.third o.xz.symm
  have yb := g.others_zero d.hy o.first F.ey o.second o.xy.symm
  have yc := g.others_zero d.hy o.first F.ey o.third o.xz.symm
  have za := g.others_zero d.hz o.second F.ez o.first o.xy
  have zc := g.others_zero d.hz o.second F.ez o.third o.yz.symm
  have wa := g.others_zero d.hw o.third F.ew o.first o.xz
  have wb := g.others_zero d.hw o.third F.ew o.second o.yz
  have eb := g.eq _ o.second
  have ec := g.eq _ o.third
  rw [d.list] at eb ec
  norm_num [d.xy,d.xz,d.xw,d.yz,d.yw,d.zw,xb,xc,yb,yc,za,zc,wa,wb,F.ex,F.ey,F.ez,F.ew] at eb ec
  have cw : C w = C z := by linear_combination (eb-ec)/3
  have ce : -C z + C x + C y = 0 := by linear_combination eb-cw
  have hp := triangle_prod (by rw [norm_neg,g.phase _ d.hz]) (g.phase _ d.hx) (g.phase _ d.hy) ce
  have hs := congrArg (fun S : Finset ℂ => S.image (fun a => ρ*a*α)) (companions ce hp)
  simp only [image_insert,image_singleton,satellites] at hs
  have hx := g.formula _ d.hx
  have hy := g.formula _ d.hy
  have hz := g.formula _ d.hz
  have hw := g.formula _ d.hw
  simp [dot,o.list,o.xy,o.xz,o.yz,xb,xc,yb,yc,za,zc,wa,wb,F.ex,F.ey,F.ez,F.ew,cw] at hx hy hz hw
  refine ⟨ρ*C z,mul_ne_zero g.scale (unit_ne (g.phase _ d.hz)),?_⟩
  rw [←hx,←hy,show ρ*(cube* -C z)*α=ρ*C z*(cube* -α) by ring,
    show ρ*(cube^2* -C z)*α=ρ*C z*(cube^2* -α) by ring] at hs
  rw [flower_eq o,rotate,image_insert,image_insert,image_insert,image_singleton,←hz,←hw,d.list]
  ext i
  have hi := iff_of_eq (congrArg (fun S : Finset ℂ => i ∈ S) hs)
  simp only [mem_insert,mem_singleton] at hi ⊢
  tauto

end Split

end Four

end Trine

end Trace

end Directions
