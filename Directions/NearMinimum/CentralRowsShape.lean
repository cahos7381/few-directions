module

public import Directions.NearMinimum.CentralRowsRadial

/-!
# A row label from ratios of successive directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}

namespace Chart

def reading (c : Chart X G) (w : Color) :=
  (c.dir w.2.1 / c.dir w.1,c.dir w.2.2 / c.dir w.1)

def shape (c : Chart X G) (a : Tri) :=
  (c.point a.b / c.point a.a,c.point a.c / c.point a.a)

def square (e : G × G) := (e.1*e.1,e.2*e.2)

variable (c : Chart X G)
include c

theorem internal (ha : a.pts ⊆ X) (hp : p ∈ X) (hn : p ∉ a.pts) :
    c.reading (ink a p) = c.shape a := by
  have hx : a.a ∈ X := ha (by simp [Tri.pts])
  have hy : a.b ∈ X := ha (by simp [Tri.pts])
  have hz : a.c ∈ X := ha (by simp [Tri.pts])
  obtain ⟨h₁,h₂,h₃⟩ := Tri.outside hn
  simp only [reading,ink,shape,c.chord hx hp h₁,c.chord hy hp h₂,c.chord hz hp h₃,
    mul_div_mul_right_eq_div]

theorem central (ha : a.pts ⊆ X) :
    c.reading (ink a 0) = square (c.shape a) := by
  have hx : a.a ∈ X := ha (by simp [Tri.pts])
  have hy : a.b ∈ X := ha (by simp [Tri.pts])
  have hz : a.c ∈ X := ha (by simp [Tri.pts])
  simp only [reading,ink,shape,square,c.radial hx,c.radial hy,c.radial hz,
    mul_div_mul_comm,c.ratio hy hx,c.ratio hz hx]

theorem vary (hx : x ∈ X) (hp : p ∈ X) (hq : q ∈ X) (hp' : p ≠ x) (hq' : q ≠ x)
    (he : c.dir (fan p x)/c.dir (fan p 0)=c.dir (fan q x)/c.dir (fan q 0)) :
    p=q := by
  rw [c.chord hx hp hp',c.chord hx hq hq',c.axis hp,c.axis hq,
    mul_div_mul_right_eq_div,mul_div_mul_right_eq_div] at he
  exact neg_inj.mp (c.inj (neg_joint hp) (neg_joint hq) (div_right_inj.mp he))

theorem vary' (hx : x ∈ X) (hp : p ∈ X) (hq : q ∈ X) (hp' : p ≠ x) (hq' : q ≠ x)
    (he : c.dir (fan p 0)/c.dir (fan p x)=c.dir (fan q 0)/c.dir (fan q x)) :
    p=q := by
  rw [c.chord hx hp hp',c.chord hx hq hq',c.axis hp,c.axis hq,
    mul_div_mul_right_eq_div,mul_div_mul_right_eq_div] at he
  exact neg_inj.mp (c.inj (neg_joint hp) (neg_joint hq) (div_left_inj.mp he))

end Chart

end CompleteViews

end Directions
