module

public import Directions.Occupancy.RichEstimate

/-!
# Summing two opposing bounds without a logarithm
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


variable {D : Finset ℝ} {P S O X Y Z : Finset ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}
    {a : Scene S P D} {b : Table I R n q}
    {V p' r s w m c d J K M N W j' s' v x y t g α β γ μ : ℕ}

namespace Rich


variable {f : ℕ → ℕ}

theorem sum_aux (hv : 0 < V) (hf : ∀ k, V ≤ k → f k=0)
    (hs : ∀ k, 0<k → k<V →
      k*V*f k ≤ k*V*f (2*k) + (32*V+128*k^2)*W)
    (m : ℕ) (hm : V≤k+m) (hk : 0<k) (hu : k≤2*V) :
    k*V*f k + 128*k^2*W ≤ (64*V+256*k*V)*W := by
  induction m generalizing k with
  | zero =>
    rw [hf k (by omega),mul_zero,zero_add]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  | succ m ih =>
    by_cases h : V ≤ k
    · rw [hf k h,mul_zero,zero_add]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    have ha := hs k hk (by omega)
    have hb := ih (k:=2*k) (by omega) (by omega) (by omega)
    linarith only [ha,hb]

theorem sum_layers (hv : 0<V) (hf : ∀ k, V ≤ k → f k=0)
    (hs : ∀ k, 0<k → k<V →
      k*V*f k ≤ k*V*f (2*k) + (32*V+128*k^2)*W) :
    f 1 ≤ 320*W := by
  have hu := sum_aux hv hf hs V (k:=1) (by omega) (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_left _ hv
  linarith only [hu,Nat.zero_le W]

theorem cost_split {z' : ℕ}
    (he : k*(k^5*J*x) ≤ W ∨ V*(k^5*J*x) ≤ 4*k*W)
    (ht : y ≤ z'+ (2*k)^5*J*x) :
    k*V*y ≤ k*V*z'+(32*V+128*k^2)*W := by
  have hy := Nat.mul_le_mul_left (k*V) ht
  rcases he with h|h
  · linarith only [hy,Nat.mul_le_mul_left V h,Nat.zero_le (k^2*W)]
  linarith only [hy,Nat.mul_le_mul_left k h,Nat.zero_le (V*W)]

end Rich

end Views

end Directions
