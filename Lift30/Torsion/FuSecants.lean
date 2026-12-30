/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuRadius

/-!
# Three distinct chord products up to inversion
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu

open scoped ComplexConjugate

variable {m : ℕ} {e r u v x y : ℂ} {V : Finset ℂ}

def cosine (x : ℂ) : ℂ := (x+x⁻¹)/2

theorem cosine_mul (hx : x ≠ 0) : 2*x*cosine x = x^2+1 := by
  unfold cosine
  field_simp

theorem cosine_neg (x : ℂ) : cosine (-x) = -cosine x := by
  unfold cosine
  rw [inv_neg]
  ring

theorem cosine_eq (hx : x ≠ 0) (hy : y ≠ 0) (he : cosine x = cosine y) :
    x = y ∨ x = y⁻¹ := by
  have h : (x-y)*(x*y-1) = 0 := by
    linear_combination -y*cosine_mul hx + x*cosine_mul hy + 2*x*y*he
  rcases mul_eq_zero.mp h with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  exact Or.inr (by rw [←one_div,eq_div_iff hy];exact sub_eq_zero.mp h)

/-- The graph equation of the real pole, with the diameter removed. -/
structure Secant (m : ℕ) (e r : ℂ) where
  x : ℂ
  y : ℂ
  left : x^(2*m) = e
  right : y^(2*m) = e
  first : x ≠ 0
  second : y ≠ 0
  chord : x + y = r*(1+x*y)
  proper : 1+x*y ≠ 0

namespace Secant
variable (a : Secant m e r)

def value : ℂ := cosine (a.x*a.y)

theorem pair_nonzero : a.x*a.y ≠ 0 := mul_ne_zero a.first a.second

theorem reflected : a.x⁻¹+a.y⁻¹ = r*(1+a.x⁻¹*a.y⁻¹) := by
  apply mul_left_cancel₀ a.pair_nonzero
  have := a.first
  have := a.second
  field_simp
  linear_combination a.chord

theorem same_left (h₁ : x+y = r*(1+x*y)) (h₂ : u+v = r*(1+u*v)) (he : x*y = u*v) :
    x = u ∨ x = v := by
  have hs : x+y = u+v := h₁.trans ((congrArg (fun z => r*(1+z)) he).trans h₂.symm)
  rw [←sub_eq_zero,←sub_eq_zero (a:=x) (b:=v),←mul_eq_zero]
  linear_combination x*hs - he

theorem alternatives (b : Secant m e r) (hv : a.value = b.value) :
    a.x = b.x ∨ a.x = b.y ∨ a.x = b.x⁻¹ ∨ a.x = b.y⁻¹ := by
  rcases cosine_eq a.pair_nonzero b.pair_nonzero hv with hh|hh
  · exact (same_left a.chord b.chord hh).imp id Or.inl
  rw [mul_inv] at hh
  exact Or.inr (Or.inr (same_left a.chord b.reflected hh))

end Secant

theorem Normal.pos (g : Normal m e r V) : 0 < m := by
  obtain ⟨k,hk⟩ := g.odd
  omega

theorem Normal.root (g : Normal m e r V) (he : e^2=1) (hx : x ∈ V) :
    x ∈ roots (4*m) := by
  rw [mem_roots (by have := g.pos;omega),show 4*m=(2*m)*2 by omega,pow_mul,g.power _ hx,he]

def Normal.edge (g : Normal m e r V) (he : e^2=1) (x : ℂ) (hx : x ∈ V) :
    Secant m e r := by
  have hh : 0 < 4*m := by have := g.pos;omega
  have hunit := roots_unit hh (g.root he hx)
  have hunit' := roots_unit hh (g.root he (g.partner x hx))
  have h := Chord.through_partner hunit g.off
  rw [Chord.Through,g.real] at h
  refine ⟨x,Chord.partner r x,g.power _ hx,g.power _ (g.partner x hx),unit_ne hunit,
    unit_ne hunit',?_,?_⟩
  · linear_combination -h
  intro hf
  apply g.proper x hx
  apply eq_neg_iff_add_eq_zero.mpr
  linear_combination r*hf - h

theorem Normal.secants (g : Normal m e r V) (he : e^2 = 1) :
    ∃ a b c : Secant m e r, a.value ≠ b.value ∧ a.value ≠ c.value ∧ b.value ≠ c.value := by
  let f := fun x => cosine (x*Chord.partner r x)
  have hs : 2 < (V.image f).card := by
    have hh : V.card ≤ 4*(V.image f).card := by
      apply card_le_mul_card_image
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      let a := g.edge he x hx
      have ht : V.filter (fun y => f y = f x) ⊆ {a.x,a.y,a.x⁻¹,a.y⁻¹} := by
        intro y hy
        obtain ⟨hy,hf⟩ := mem_filter.mp hy
        simp only [mem_insert,mem_singleton]
        exact (g.edge he y hy).alternatives a hf
      apply (card_le_card ht).trans
      exact (card_insert_le ..).trans (Nat.succ_le_succ
        ((card_insert_le ..).trans (Nat.succ_le_succ card_le_two)))
    rw [g.size] at hh
    omega
  obtain ⟨z₁,h₁,z₂,h₂,z₃,h₃,h₁₂,h₁₃,h₂₃⟩ := two_lt_card.mp hs
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h₂
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h₃
  exact ⟨g.edge he x hx,g.edge he y hy,g.edge he z hz,h₁₂,h₁₃,h₂₃⟩


end Fu

end Directions.BandGap.Lift

