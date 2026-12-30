module

public import Addenda.Angles.AngleGridWave

/-!
# A strict comparison on a rational grid costs at least one mesh interval
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleGrid

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}

variable {f : ι → ℝ} {a : ι} {z : ι → ℤ} {N : ℕ}

theorem separation (hN : 0<N) (i j k l : ι) (t : ℤ)
    (h : fractions N z k + fractions N z l + t < fractions N z i + fractions N z j) :
    fractions N z k + fractions N z l + t + 1/(N:ℝ) ≤ fractions N z i + fractions N z j := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  unfold fractions at *
  field_simp at h ⊢
  have hf : z k+z l+(N:ℤ)*t<z i+z j := by
    have hp : (z k:ℝ)+z l+(N:ℝ)*t<z i+z j := by linarith
    exact_mod_cast hp
  have hh : (z k:ℝ)+z l+(N:ℝ)*t+1≤z i+z j := by
    exact_mod_cast Int.add_one_le_of_lt hf
  linarith

theorem ordered.separate (h : ordered f (fractions N z)) (hf : normalized a f)
    (hg : normalized a (fractions N z)) (hN : 0<N) (i j k l : ι) (t : ℤ)
    (he : f k+f l+t<f i+f j) :
    fractions N z k+fractions N z l+t+1/(N:ℝ)≤fractions N z i+fractions N z j :=
  separation hN i j k l t (lt_of_not_ge (mt (h.all hf hg i j k l t).mpr (not_le_of_gt he)))

def slot (hn : 0<n) (k : ℕ) : Fin n := ⟨k%n,Nat.mod_lt _ hn⟩

def hard (n : ℕ) (i : Fin n) : ℝ := Int.fract (wave n i.val)

def replay (hn : 0<n) (y : Fin n → ℝ) (k : ℕ) : ℝ :=
  y (slot hn k)+⌊wave n k⌋

theorem slot_close (hn : 0<n) : slot hn n=slot hn 0 := by simp [slot]

theorem hard_normal (hn : 0<n) : normalized (slot hn 0) (hard n) := by
  refine ⟨by simp [hard,slot,wave_zero],fun i => ?_⟩
  exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem hard_read (hn : 0<n) (hk : k≤n) :
    hard n (slot hn k)=wave n k-⌊wave n k⌋ := by
  rcases hk.eq_or_lt with rfl|hk
  · rw [slot_close,(hard_normal hn).1,wave_last hn,Int.floor_intCast,sub_self]
  simp only [hard,slot,Nat.mod_eq_of_lt hk,Int.fract]

theorem replay_zero {hn : 0<n} {y : Fin n → ℝ} (hg : normalized (slot hn 0) y) :
    replay hn y 0=wave n 0 := by simp [replay,hg.1,wave_zero]

theorem replay_last {hn : 0<n} {y : Fin n → ℝ} (hg : normalized (slot hn 0) y) :
    replay hn y n=wave n n := by simp [replay,slot_close,hg.1,wave_last hn]

end AngleGrid

end Directions
