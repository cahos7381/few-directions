module

public import Addenda.Incidence.Trine4Recover

/-!
# The direction fixes the scale up to sign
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

theorem multiplier (hh : 0 < h) (hu : u ∈ roots h) (hs : q*u ∈ roots h) : q ∈ roots h := by
  have hp := mul_mem_roots hh hs (inv_mem_roots hh hu)
  rwa [mul_inv_cancel_right₀ (unit_ne (roots_unit hh hu))] at hp

theorem fix_scale (hx : X ∈ tests (roots h) p) (hp : p ≠ 0) (hq : q ≠ 0)
    (he : X = rotate q Z) (hn : ∑ z ∈ Z, z ≠ 0)
    (hz : moment Z (r*p) (productOf Z)=0) : q^2*r=1 := by
  obtain ⟨_,hc,hf,_⟩ := mem_tests.mp hx
  rw [he,rot_n hq] at hc
  have hv := rot_moment hq hc (r*p)
  rw [hz,mul_zero,←he] at hv
  have hm : ∑ x ∈ X, x ≠ 0 := by
    rw [he,rotate,sum_image (show Set.InjOn (q*·) ↑Z from
      fun _ _ _ _ h => mul_left_cancel₀ hq h),←mul_sum]
    exact mul_ne_zero hq hn
  apply mul_right_cancel₀ hp
  apply mul_right_cancel₀ hm
  unfold moment at hv hf
  linear_combination hv - hf

theorem quadratic_shape (Q : TripleSet h Y) (hx : X ∈ tests (roots h) (key Y))
    (g : Layout X Y E 2 C ρ) :
    ∃ α β γ q, Ordered h Y α β γ ∧ q ∈ roots h ∧ q^2*(-productOf Y)=1 ∧
      X = rotate q (seed α β γ) := by
  obtain ⟨α,β,γ,x,y,z,w,F⟩ := g.quadratic Q rfl
  have O := F.o
  obtain ⟨q,hq,he⟩ := F.recover g
  have hb : β*β ∈ seed α β γ := by simp [seed]
  have hs := (mem_tests.mp hx).1
  rw [he] at hs
  have hu := multiplier Q.pos (O.basis hb) (hs (show q*(β*β) ∈ rotate q (seed α β γ) from mem_image_of_mem _ hb))
  refine ⟨α,β,γ,q,O,hu,fix_scale hx (unit_ne Q.unit) hq he ?_ ?_,he⟩
  · have ht := Q.reference.ne
    rw [O.list] at ht
    simp [O.xy,O.xz,O.yz] at ht
    have hf := mul_ne_zero (sub_ne_zero.mpr O.yz) ht
    have hc := O.four
    obtain ⟨_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := units_four
      (show Phase.UnitSet (seed α β γ) from fun _ h => roots_unit Q.pos (O.basis h))
      hc (show seed α β γ={α*β,β*β,-(α*γ),-(γ*γ)} from rfl)
    simp only [seed,sum_insert (by simp [h₁,h₂,h₃] : α*β ∉ ({β*β,-(α*γ),-(γ*γ)} : Finset ℂ)),
      sum_insert (by simp [h₄,h₅] : β*β ∉ ({-(α*γ),-(γ*γ)} : Finset ℂ)),
      sum_insert (by simpa using h₆ : -(α*γ) ∉ ({-(γ*γ)} : Finset ℂ)),sum_singleton]
    intro h
    exact hf (by linear_combination h)
  exact O.equation

end Four

end Trine

end Trace

end Directions
