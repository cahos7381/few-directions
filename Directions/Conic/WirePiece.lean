module

public import Directions.Conic.WireStrip
public import Directions.Occupancy.SweepChoice
public import Directions.Occupancy.SweepCrossings
public import Directions.Occupancy.Monotone

/-!
# Long intervals on which four quadratic signs are fixed
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {Q : ℕ → ℂ} {H : Coeff} {u₁ v₁ : Quad ℝ} {F : ℕ → ℝ}

theorem quad_guard (f : Quad ℝ) : Guard 2 (fun x y => Same (f.eval x) (f.eval y)) := by
  let h : Coeff := ![f.a,0,0,f.b,0,f.c]
  have he := poly_guard (Equation.freeY h) (Equation.free_degree h)
  apply he.imp le_rfl
  intro x y hx
  simpa [Consistent,Equation.freeY,h,Quad.eval] using hx

def Fixed (F : ℕ → ℝ) (m : ℕ) (q : ℝ → ℝ) := ∀ i≤m, Same (q (F 0)) (q (F i))

theorem Fixed.same {f : ℝ → ℝ} (h : Fixed F m f) (hi : i≤m) (hj : j≤m) :
    Same (f (F i)) (f (F j)) :=
  ⟨(h _ hi).1.symm.trans (h _ hj).1,(h _ hi).2.symm.trans (h _ hj).2⟩

theorem Fixed.sign {f : ℝ → ℝ} (h : Fixed F m f) (g : ℕ → ℝ) :
    FixedSign f ((range (m+1)).image fun i => (F i,g i)) := by
  rcases le_or_gt 0 (f (F 0)) with he|he
  · left
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (h _ (Nat.le_of_lt_succ (mem_range.mp hi))).nonneg.mp he
  right
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact ((h _ (Nat.le_of_lt_succ (mem_range.mp hi))).1.mp he).le

theorem constant_window (D : ℕ → ℕ) (hm : 17*m≤n)
    (hd : ∀ i j, i≤j → j≤n → D i≤D j) (hh : D n≤16) :
    ∃ s, s+m≤n ∧ ∀ j≤m, D s = D (s+j) := by
  by_contra! he
  have h (i : ℕ) (hi : i≤17) : i≤D (i*m) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hl := (Nat.mul_le_mul_right m hi).trans hm
      rw [Nat.succ_mul] at hl ⊢
      obtain ⟨j,hj,hn⟩ := he _ hl
      have h₀ := hd (i*m) (i*m+j) (by omega) (by omega)
      have h₁ := hd (i*m+j) (i*m+m) (by omega) hl
      have := ih (by omega)
      omega
  have := (h 17 le_rfl).trans (hd _ n hm le_rfl)
  omega

theorem four_signs (a b c d : Quad ℝ) (hm : 17*m≤n)
    (hf : ∀ i j, i≤j → j≤n → F i≤F j) :
    ∃ s, s+m≤n ∧ Fixed (win F s) m a.eval ∧ Fixed (win F s) m b.eval ∧
      Fixed (win F s) m c.eval ∧ Fixed (win F s) m d.eval := by
  obtain ⟨B,hb,hu⟩ := (quad_guard a).and ((quad_guard b).and ((quad_guard c).and (quad_guard d)))
  have hk : steps B (F n) ≤ 16 := by
    unfold steps
    have hl := card_filter_le B (· ≤ F n)
    have hr := card_filter_le B (· < F n)
    omega
  obtain ⟨s,hs,hh⟩ := constant_window (fun i => steps B (F i)) hm
    (fun i j hij hj => steps_mono B (hf i j hij hj)) hk
  have ha (j) (hj : j≤m) :=
    hu (F s) (F (s+j)) (hf _ _ (by omega) (by omega))
      (uncut_of_steps (hf _ _ (by omega) (by omega)) (hh j hj))
  exact ⟨s,hs,fun j hj => (ha j hj).1,fun j hj => (ha j hj).2.1,
    fun j hj => (ha j hj).2.2.1,fun j hj => (ha j hj).2.2.2⟩

end Wiring

end Directions
