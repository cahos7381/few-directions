module

public import Directions.Occupancy.RootTransfer

/-!
# Elimination for a fractional linear graph on two root cosets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mobius

variable {h : ℕ} {S T : Finset ℂ} {X Y : ℂ → ℂ} {x y A B C a b c s t : ℂ}

structure Graph (S : Finset ℂ) (h : ℕ) (X Y : ℂ → ℂ) (A B C : ℂ) : Prop where
  inj : Set.InjOn X ↑S
  left : ∀ i ∈ S, X i ∈ roots h
  right : ∀ i ∈ S, Y i ∈ roots h
  rel : ∀ i ∈ S, A + X i*Y i*B = X i + Y i*C
  bn : B ≠ 0
  cn : C ≠ 0
  det : A*B ≠ C

theorem eliminate (he : A+x*y*B = x+y*C) : y*(C-x*B) = A-x := by
  linear_combination -he

namespace Graph

theorem quartic (g : Graph S h X Y A B C)
    (hs : s ≠ 0) (hT : T ⊆ S)
    (he : ∀ i ∈ T, a+(s*(X i)^2)*(t*(Y i)^2)*b = s*(X i)^2+t*(Y i)^2*c) :
    T.card ≤ 4 := by
  rw [←card_image_of_injOn (g.inj.mono (coe_subset.mpr hT))]
  refine Polar.quartic_le (a := s*t*b-s*B^2) (b := 2*s*B*C-2*s*t*b*A)
    (c := a*B^2-s*C^2+s*t*b*A^2-t*c) (d := -2*a*B*C+2*t*c*A) (e := a*C^2-t*c*A^2) ?_ ?_
  · rintro ⟨h₁,h₂⟩
    apply mul_ne_zero (mul_ne_zero hs g.bn) (sub_ne_zero.mpr g.det)
    linear_combination -A*h₁-h₂/2
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  let x := X i
  let y := Y i
  have hm : y*(C-x*B) = A-x := eliminate (g.rel i (hT hi))
  linear_combination (C-x*B)^2*(he i hi) -
    (s*t*b*x^2-t*c)*(y*(C-x*B)+(A-x))*hm

theorem quadratic (g : Graph S h X Y A B C)
    (hs : s ≠ 0) (hT : T ⊆ S) (hc : 2 < T.card)
    (he : ∀ i ∈ T, a+(s*X i)*(t*Y i)*b = s*X i+t*Y i*c) :
    a = s*A ∧ t*b = B ∧ t*c = s*C := by
  let c₂ := s*B-s*t*b
  let c₁ := -a*B-s*C+s*t*b*A+t*c
  let c₀ := a*C-t*c*A
  have h (i) (hi : i ∈ T) : c₂*(X i)^2+c₁*(X i)+c₀ = 0 := by
    unfold c₂ c₁ c₀
    linear_combination (C-X i*B)*(he i hi) -
      (s*t*b*X i-t*c)*eliminate (g.rel i (hT hi))
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp hc
  have hn {u v} (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v) : X u ≠ X v :=
    fun he => hne (g.inj (hT hu) (hT hv) he)
  obtain ⟨h₂,h₁,h₀⟩ := Grid.quadratic_vanish (hn hi hj hij) (hn hi hk hik) (hn hj hk hjk)
    (h i hi) (h j hj) (h k hk)
  unfold c₂ at h₂
  unfold c₁ at h₁
  unfold c₀ at h₀
  have hb : t*b = B := by
    apply mul_left_cancel₀ hs
    linear_combination -h₂
  have ha : a = s*A := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr g.det)
    linear_combination -A*h₁ - A^2*h₂ - h₀
  refine ⟨ha,hb,?_⟩
  linear_combination h₁ + A*h₂ + B*ha

end Graph

end Mobius

end Directions
