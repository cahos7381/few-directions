module

public import Directions.Occupancy.LookTable
public import Directions.Occupancy.TenthRecord

/-!
# Separating arbitrary triangle shapes while preserving the planar incidence relation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}


/-- A shear of the three shape coordinates and the dual projective map. -/
def shift (w μ : ℝ) (a : Shape) : Shape := ⟨a.t+w*a.u+μ*a.v,a.u,a.v⟩

def chartPoint (w μ : ℝ) (p : ℂ) : ℂ :=
  ⟨(p.re-w*p.im)/(1+μ*p.im), p.im/(1+μ*p.im)⟩

def regular (μ : ℝ) (p : ℂ) := 1+μ*p.im ≠ 0

theorem inject_chart (hx : regular μ x) (hy : regular μ y)
    (h : chartPoint w μ x = chartPoint w μ y) : x=y := by
  unfold regular at hx hy
  obtain ⟨h₁,h₂⟩ := Complex.ext_iff.mp h
  simp only [chartPoint,div_eq_div_iff hx hy] at h₁ h₂
  have he : x.im = y.im := by linarith only [h₂]
  refine Complex.ext ?_ he
  rw [he] at h₁
  have := mul_right_cancel₀ hy h₁
  linarith only [this]

theorem incidence {a b c : ℝ} (h : Agrees A a b c) (h' : Agrees B a b c)
    (ht : (shift w μ A).t ≠ (shift w μ B).t) (hp : regular μ (eye a b c)) :
    ST.Hit (line (shift w μ A) (shift w μ B)) (chartPoint w μ (eye a b c)) := by
  have h₁ := h.2.2.2
  have h₂ := h'.2.2.2
  have hd := sub_ne_zero.mpr ht.symm
  unfold regular at hp
  rw [mul_comm μ] at hp
  simp only [ST.Hit,ST.val,Views.line,chartPoint]
  field_simp
  simp only [shift]
  linear_combination h₂ - h₁

def scale (w μ : ℝ) (l : ℂ) := 1+w*l.re+μ*l.im

def preline (w μ : ℝ) (l : ℂ) : ℂ :=
  ⟨l.re / scale w μ l,l.im / scale w μ l⟩

theorem equation (hp : regular μ p) :
    ST.Hit l (chartPoint w μ p) ↔ l.re*p.re-l.im=scale w μ l*p.im := by
  simp only [ST.Hit,ST.val,chartPoint,scale]
  unfold regular at hp
  rw [mul_comm μ] at hp
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem pull (hp : regular μ p) (hl : scale w μ l ≠ 0) :
    ST.Hit l (chartPoint w μ p) ↔ ST.Hit (preline w μ l) p := by
  rw [equation hp]
  simp only [ST.Hit,ST.val,preline]
  field_simp

theorem vertical (hx : regular μ x) (hy : regular μ y)
    (ha : ST.Hit l (chartPoint w μ x)) (hb : ST.Hit l (chartPoint w μ y))
    (hl : scale w μ l = 0) : x.re=y.re := by
  rw [equation hx,hl,zero_mul,sub_eq_zero] at ha
  rw [equation hy,hl,zero_mul,sub_eq_zero] at hb
  have hn : l.re ≠ 0 := by
    intro he
    have hi : l.im=0 := by rw [←ha,he,zero_mul]
    simp [scale,he,hi] at hl
  exact mul_left_cancel₀ hn (ha.trans hb.symm)

end Spread

end Views

end Directions
