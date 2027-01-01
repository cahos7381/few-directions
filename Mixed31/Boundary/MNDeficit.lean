/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Boundary.MNPacking
public import Mixed31.Boundary.MNSlack

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! The pointwise loss consists of a uniform slack, the gain from
enlarging the terminal neighbourhood, and a multiple of the fraction
of failed pairs in the initial neighbourhood. -/

open Real
open scoped Pointwise
variable {K : IntermediateField ℚ ℂ} {ρ σ : ℝ} {D c m : ℕ} {A B T : Finset ℂ}
  {u x y t a : ℂ} {S W : Set ℂ}
variable {R : ℝ} (h : Cover K u ρ D c m T)

theorem local_loss (ht : t≠0) (hx : x∈A) (hs : 0<σ) (hR : 0≤R)
    (hr : (m:ℝ)*σ+log (2*((m:ℝ)+1)^c) ≤ m*ρ+R) :
    max ((m:ℝ)*σ-gain A h.S u m t x) 0 ≤
      R+(log (num A h.W (u^m*t) x)-log (num A h.S (u^m*t) x))+
      (2*(m*σ)/T.card)*(misses A T h.S t x / num A h.S t x) :=
  loss_point (by positivity) (by exact_mod_cast card_pos.mpr h.nonempty) (by positivity)
    (num_pos h.zero t hx) (num_power h.nested _ _ _ m) (num_wide h.wide _ _ _)
    (misses_nonneg ..) hR (hr.trans (add_le_add_left h.mass R)) (packing h ht A x)

theorem gain_deficit {e : ℕ} (ht : t≠0) (hs : 0<σ) (hR : 0≤R)
    (hr : (m:ℝ)*σ+log (2*((m:ℝ)+1)^c) ≤ m*ρ+R)
    (hm : ∀ a∈T, Step A e (t*a)) :
    (∑ x∈A, max ((m:ℝ)*σ-gain A h.S u m t x) 0) ≤
      (R+D)*A.card+2*(m*σ)*D*e := by
  have hn : (0:ℝ)<T.card := by exact_mod_cast card_pos.mpr h.nonempty
  refine (sum_le_sum fun _ hx => local_loss h ht hx hs hR hr).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  refine add_le_add ?_ ?_
  · rw [add_mul,mul_comm (A.card:ℝ) R]
    exact add_le_add_right (wide_gain h A _) _
  refine (mul_le_mul_of_nonneg_left (total_misses h hm) (by positivity)).trans_eq ?_
  field_simp

end Directions.Critical.ComplexGap.Mixed.Neigh
