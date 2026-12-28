module

public import Directions.Occupancy.TenthRow

/-!
# The pullback of an observation line determines the line in each row
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n h k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}

variable {D : Finset ℝ} {P S O X : Finset ℂ} {p : ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}

namespace Scene

theorem converse {a b c : ℂ} (ha : p.re ≠ a.re) (hb : p.re ≠ b.re) (hc : p.re ≠ c.re)
    (hne : slope p a ≠ slope p b) (h : quad a b c l p = 0) :
    ST.Hit l (eye (slope p a) (slope p b) (slope p c)) := by
  change l.re*slope p c-l.im =
    (slope p a-slope p c)/(slope p a-slope p b)
  rw [eq_div_iff (sub_ne_zero.mpr hne)]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha.symm)
    (sub_ne_zero.mpr hb.symm)) (sub_ne_zero.mpr hc.symm))
  rw [quad,←cycle p a c,←cycle p a b,turn_ratio ha hc,turn_ratio ha hb,diff_slope hc] at h
  linear_combination h

variable (a : Scene S P D)

def reading (L i : ℕ) (p : ℂ) := look D L (a.record L i p)

theorem condition (hi : i+2 < S.card) (hp : p ∈ P) (hc : Loose.Clean a.g i p)
    (hf : a.Fits L p i) : ST.Hit l (a.reading L i p) ↔
      quad (a.g.v i) (a.g.v (i+1)) (a.g.v (i+2)) l p = 0 := by
  obtain ⟨hx,hy,hz⟩ := a.read hp hi hf
  obtain ⟨h₁,h₂,h₃⟩ := hf.1
  have ha := a.side hp (by omega) h₁
  have hb := a.side hp (by omega) h₂
  have hd := a.side hp hi h₃
  have hn := a.distinct hp (by omega) (by omega) h₁ h₂ hc.1
  rw [reading,look,hx,hy,hz]
  exact ⟨quad_zero ha hb hd hn,converse ha hb hd hn⟩

theorem reading_inj (hi : i+2 < S.card) (hb : X ⊆ P) (hc : ∀ p ∈ X, Loose.Clean a.g i p)
    (L : ℕ) : Set.InjOn (a.reading L i) ↑(X.filter fun p => a.Fits L p i) := by
  intro x hx y hy he
  have hm := a.look_inj (L := L) hb hi hc (mem_image_of_mem (a.record L i) hx)
    (mem_image_of_mem (a.record L i) hy) he
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact Board.unique_observer (a.g.oriented i (i+1) (i+2) (by omega) (by omega) hi).ne'
    (a.toBoard.matched (hb hx) (hb hy) hi hi hx' hy' hm)

end Scene

end Views

end Directions
