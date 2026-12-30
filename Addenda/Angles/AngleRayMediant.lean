module

public import Addenda.Angles.AngleRayBlend

/-!
# The mediant gives a second grid without multiplying the denominators
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleRay

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}
open AngleGrid

variable {a : ι} {f g h : ι → ℝ} {z v : ι → ℤ} {M N : ℕ}

def weight (M N : ℕ) : ℝ := (N:ℝ)/((M:ℝ)+N)

theorem weight_pos (hM : 0<M) (hN : 0<N) : 0<weight M N := by unfold weight;positivity

theorem weight_lt (hM : 0<M) (N : ℕ) : weight M N<1 := by
  unfold weight
  rw [div_lt_one (by positivity : 0<(M:ℝ)+N)]
  exact lt_add_of_pos_left _ (by positivity)

theorem mediant (hM : 0<M) (hN : 0<N) (z v : ι → ℤ) :
    blend (weight M N) (fractions M z) (fractions N v)=fractions (M+N) (z+v) := by
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  ext i
  rw [blend,weight,fractions,fractions,fractions,Pi.add_apply,Int.cast_add,Nat.cast_add]
  field_simp
  ring

def onGrid (a : ι) (f : ι → ℝ) (N : ℕ) (v : ι → ℤ) :=
  0<N ∧ v a=0 ∧ comparisons f (fractions N v)

theorem onGrid.normal (hg : onGrid a f M z) (hf : normalized a f) :
    normalized a (fractions M z) :=
  hg.2.2.normal hf (normalize_eq_zero _ _ hg.2.1)

theorem onGrid.combine (hg : onGrid a f M z) (hv : weakGrid a f N v) :
    onGrid a f (M+N) (z+v) := by
  have h := blend_same (weight_pos hg.1 hv.1).le (weight_lt hg.1 N)
    (relax.join (reflect_eq hg.2.2) hv.2.2)
  rw [mediant hg.1 hv.1] at h
  exact ⟨Nat.add_pos_left hg.1 N,by simp [hg.2.1,hv.2.1],compose_eq hg.2.2 h⟩

theorem mediant_ne (hM : 0<M) (hN : 0<N) (hh : fractions N v≠fractions M z) :
    fractions (M+N) (z+v)≠fractions M z := by
  rw [←mediant hM hN]
  exact blend_ne (weight_pos hM hN) hh

end AngleRay

end Directions
