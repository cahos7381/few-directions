module

public import Directions.Rigidity.Trace27GridMap

/-!
# Integrating the counts of all lower levels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wolff.Lattice

open scoped Classical
variable {n i j : ℕ} {t B R h M : ℝ} {u : ℕ → ℕ → ℝ}
variable {X Y : Mesh}


open MeasureTheory

def weight (p q : ℕ) (f : Node → ℝ) (B : ℝ) : ℝ := ∑ a ∈ rect p q, (B-f a)

def countBelow (p q : ℕ) (f : Node → ℝ) (t : ℝ) : ℝ := (cell p q f t).card

theorem countBelow_sum (p q : ℕ) (f : Node → ℝ) :
    countBelow p q f = fun t =>
      ∑ a ∈ rect p q, (Set.Ici (f a)).indicator (fun _ => (1:ℝ)) t := by
  funext t
  simp only [countBelow,cell,Set.indicator,Set.mem_Ici]
  exact (sum_boole (R:=ℝ) (fun a => f a ≤ t) (rect p q)).symm

theorem single_int (B r : ℝ) :
    Integrable (Set.indicator (Set.Ici r) (fun _ => (1:ℝ))) (volume.restrict (Set.Iic B)) := by
  change IntegrableOn _ (Set.Iic B)
  rw [integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet, Set.Ici_inter_Iic]
  exact integrableOn_const

theorem below_int (p q : ℕ) (f : Node → ℝ) (B : ℝ) :
    Integrable (countBelow p q f) (volume.restrict (Set.Iic B)) := by
  rw [countBelow_sum]
  exact integrable_finsetSum _ (fun a _ => single_int B (f a))

theorem weighted (p q : ℕ) (f : Node → ℝ) (hf : ∀ a ∈ rect p q, f a ≤ B) :
    (∫ t in Set.Iic B, countBelow p q f t) = weight p q f B := by
  rw [countBelow_sum, integral_finsetSum _ (fun a _ => single_int B (f a))]
  apply sum_congr rfl
  intro a ha
  rw [setIntegral_indicator measurableSet_Ici,Set.Iic_inter_Ici,setIntegral_const,
    Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr (hf a ha)),smul_eq_mul,mul_one]

theorem euler_integral (rise : rising n u) (B : ℝ) :
    (∫ t in Set.Iic B, countBelow n (n+1) (hor u) t) +
    (∫ t in Set.Iic B, countBelow (n+1) n (ver u) t) ≤
    (∫ t in Set.Iic B, countBelow (n+1) (n+1) (level u) t) +
    (∫ t in Set.Iic B, countBelow n n (quad u) t) := by
  rw [← integral_add (below_int _ _ _ _) (below_int _ _ _ _),
    ← integral_add (below_int _ _ _ _) (below_int _ _ _ _)]
  apply integral_mono ((below_int _ _ _ _).add (below_int _ _ _ _))
    ((below_int _ _ _ _).add (below_int _ _ _ _))
  intro t
  simp only [Pi.add_apply,countBelow]
  exact_mod_cast euler rise t

theorem weighted_euler (rise : rising n u)
    (hu : ∀ i j, i ≤ n → j ≤ n → u i j ≤ B) :
    weight n (n+1) (hor u) B + weight (n+1) n (ver u) B ≤
    weight (n+1) (n+1) (level u) B + weight n n (quad u) B := by
  have hn : ∀ a ∈ rect (n+1) (n+1), level u a ≤ B := by
    rintro ⟨i,j⟩ h
    simp [rect] at h
    exact hu i j (by omega) (by omega)
  have he : ∀ a ∈ rect n (n+1), hor u a ≤ B := by
    rintro ⟨i,j⟩ h
    simp [rect] at h
    exact max_le (hu i j (by omega) (by omega)) (hu (i+1) j (by omega) (by omega))
  have hv : ∀ a ∈ rect (n+1) n, ver u a ≤ B := by
    rintro ⟨i,j⟩ h
    simp [rect] at h
    exact max_le (hu i j (by omega) (by omega)) (hu i (j+1) (by omega) (by omega))
  have hf : ∀ a ∈ rect n n, quad u a ≤ B := by
    rintro ⟨i,j⟩ h
    simp [rect] at h
    exact max_le (he (i,j) (by simp [rect];omega)) (he (i,j+1) (by simp [rect];omega))
  rw [← weighted n (n+1) _ he, ← weighted (n+1) n _ hv,
    ← weighted (n+1) (n+1) _ hn, ← weighted n n _ hf]
  exact euler_integral rise B

end Wolff.Lattice

end Directions
