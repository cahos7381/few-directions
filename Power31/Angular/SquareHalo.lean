/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SquareCells

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Stopping by distance from a retained rank
-/

variable {M b d w u v i j z x y l k L K B t r s : ℕ} {G E : Finset ℕ}
  {f g : ℕ → ℝ} {p : ℕ → ℕ → ℝ}


def CloseTo (G : Finset ℕ) (v x : ℕ) : Prop :=
  ∃ y ∈ G, x ≤ y+v ∧ y ≤ x+v

def Near (G : Finset ℕ) (v i : ℕ) : Prop :=
  ∃ y ∈ G, i*v ≤ y+v ∧ y < (i+2)*v

def halo (G : Finset ℕ) (v x : ℕ) : ℝ := if CloseTo G v x then 1 else 0

def haloSum (M : ℕ) (G : Finset ℕ) (v : ℕ) : ℝ := ∑ x ∈ range M, halo G v x

def border (M v x : ℕ) : ℝ := if x < v ∨ M ≤ x+v then 1 else 0

def paint (M : ℕ) (G : Finset ℕ) (f : ℕ → ℝ) (v x : ℕ) : ℝ :=
  if (x/v+1)*v ≤ M ∧ Near G v (x/v) then nine f v (x/v) ^ 2 else 0

def total (M : ℕ) (G : Finset ℕ) (f : ℕ → ℝ) (v : ℕ) :=
  ∑ x ∈ range M, paint M G f v x

theorem nine_nonneg (f : ℕ → ℝ) (v i : ℕ) : 0 ≤ nine f v i := flat_nonneg ..

theorem near_of_close (hc : CloseTo G v x) (hv : 0 < v) : Near G v (x/v) := by
  obtain ⟨y,hy,h₁,h₂⟩ := hc
  obtain ⟨h₃,h₄⟩ := cell_bounds x hv
  rw [add_mul,one_mul] at h₄
  exact ⟨y,hy,by omega,by rw [add_mul];omega⟩

theorem near_of_mem (hx : x ∈ G) (hv : 0 < v) : Near G v (x/v) :=
  near_of_close ⟨x,hx,by omega,by omega⟩ hv

theorem halo_nonneg (G : Finset ℕ) (v x : ℕ) : 0 ≤ halo G v x := by
  unfold halo
  split <;> norm_num

theorem halo_mono (G : Finset ℕ) (x : ℕ) (h : w ≤ v) : halo G w x ≤ halo G v x := by
  by_cases hh : CloseTo G w x
  · have h' : CloseTo G v x := by
      obtain ⟨y,hy,h₁,h₂⟩ := hh
      exact ⟨y,hy,by omega,by omega⟩
    rw [halo,halo,ite_eq_left hh,ite_eq_left h']
  rw [halo,ite_eq_right hh]
  exact halo_nonneg ..

theorem haloSum_nonneg (M : ℕ) (G : Finset ℕ) (v : ℕ) : 0 ≤ haloSum M G v :=
  sum_nonneg fun _ _ => halo_nonneg ..

theorem haloSum_le (M : ℕ) (G : Finset ℕ) (v : ℕ) : haloSum M G v ≤ M := by
  calc
    _ ≤ ∑ _x ∈ range M, (1:ℝ) := sum_le_sum fun x _ => by unfold halo;split <;> norm_num
    _ = _ := by simp

theorem border_nonneg (M v x : ℕ) : 0 ≤ border M v x := by
  unfold border
  split <;> norm_num

theorem border_sum (M v : ℕ) : (∑ x ∈ range M, border M v x) ≤ 2*v := by
  let U := (range M).filter fun x => x < v ∨ M ≤ x+v
  have hu : U ⊆ range v ∪ bar (M-v) v := by
    intro x hx
    simp only [U,mem_filter,mem_range] at hx
    simp only [mem_union,mem_range,mem_bar]
    omega
  have hcard := (card_le_card hu).trans (card_union_le _ _)
  rw [card_range,bar_size] at hcard
  unfold border
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,two_mul]
  exact_mod_cast hcard

theorem paint_nonneg (M : ℕ) (G : Finset ℕ) (f : ℕ → ℝ) (v x : ℕ) :
    0 ≤ paint M G f v x := by
  unfold paint
  split
  · exact sq_nonneg _
  exact le_rfl

theorem paint_le (hf : Monotone f) (M : ℕ) (G : Finset ℕ) (v x : ℕ) :
    paint M G f v x ≤ 1 := by
  unfold paint
  split
  · exact pow_le_one₀ (nine_nonneg ..) (flat_one hf _ _)
  exact zero_le_one

theorem total_nonneg (M : ℕ) (G : Finset ℕ) (f : ℕ → ℝ) (v : ℕ) :
    0 ≤ total M G f v := sum_nonneg fun _ _ => paint_nonneg ..

theorem total_le (hf : Monotone f) (M : ℕ) (G : Finset ℕ) (v : ℕ) : total M G f v ≤ M := by
  calc
    _ ≤ ∑ _x ∈ range M, (1:ℝ) := sum_le_sum fun _ _ => paint_le hf _ _ _ _
    _ = _ := by simp

theorem total_zero (h : M < v) (G : Finset ℕ) (f : ℕ → ℝ) : total M G f v = 0 := by
  apply sum_eq_zero
  intro x hx
  rw [paint,ite_eq_right]
  intro hh
  rw [add_mul,one_mul] at hh
  omega

def further (M : ℕ) (G : Finset ℕ) (f : ℕ → ℝ) (w u x : ℕ) : ℝ :=
  paint M G f w x + (halo G (8*u) x - halo G w x)

theorem further_nonneg (hu : w ≤ u) (M : ℕ) (G : Finset ℕ) (f : ℕ → ℝ) (x : ℕ) :
    0 ≤ further M G f w u x :=
  add_nonneg (paint_nonneg ..) (sub_nonneg.mpr (halo_mono G x (by omega)))

theorem further_sum (M : ℕ) (G : Finset ℕ) (f : ℕ → ℝ) (w u : ℕ) :
    (∑ x ∈ range M, further M G f w u x) = total M G f w + (haloSum M G (8*u)-haloSum M G w) := by
  simp only [further,total,haloSum,sum_add_distrib,sum_sub_distrib]

end Directions.BandGap.Lift.Polar
