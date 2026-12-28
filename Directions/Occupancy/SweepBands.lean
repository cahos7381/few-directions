module

public import Directions.Occupancy.SweepRanks

/-!
# Subdividing a band only when its accumulated variation pays for it
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sweep

open scoped Classical

variable {α : Type*} {E F : Finset α} {w : α → ℕ} {e f : α}
    {n k b i j t u m : ℕ}

namespace Frame

variable (a : Frame E)

def cost (k b : ℕ) (e : α) (t : ℕ) := miss k b (a.low e t) (a.high e t)

def spent (k b t : ℕ) := ∑ e ∈ E, a.w e * travel (a.cost k b e) t

theorem budget (hs : a.Stable n m) (k u : ℕ) :
    (∑ b ∈ range u, a.spent k b n) ≤ 2*m*a.mass^2 := by
  unfold spent
  rw [sum_comm,show 2*m*a.mass^2 = a.mass*(2*m*a.mass) by ring]
  conv_rhs => lhs;rw [mass]
  rw [sum_mul]
  apply sum_le_sum
  intro e he
  rw [←mul_sum]
  exact Nat.mul_le_mul_left _ ((motion_sum ..).trans (a.variation hs he))

theorem spent_mono (k b : ℕ) : Monotone (a.spent k b) := by
  intro i j hij
  exact sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (travel_mono _ hij)

def band (k t : ℕ) := a.below t (a.y t) / k

def label (k t : ℕ) := (a.band k t,a.spent k (a.band k t) t / k^2)

def tiles (k n : ℕ) : Finset (ℕ × ℕ) :=
  (range (a.mass/k+1)).sigma (fun b => range (a.spent k b n / k^2 + 1)) |>.image
    (fun p => (p.1,p.2))

theorem mem_tiles (ht : t ≤ n) (k : ℕ) : a.label k t ∈ a.tiles k n := by
  have hb : a.band k t ≤ a.mass/k :=
    Nat.div_le_div_right ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (a.balance t).le))
  have hc := Nat.div_le_div_right (c := k^2) (a.spent_mono k (a.band k t) ht)
  exact mem_image.mpr ⟨⟨a.band k t,a.spent k (a.band k t) t / k^2⟩,
    mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb),mem_range.mpr (Nat.lt_succ_of_le hc)⟩,rfl⟩

theorem count (hs : a.Stable n m) (k : ℕ) :
    k^2*(a.tiles k n).card ≤ 2*m*a.mass^2+k*a.mass+k^2 := by
  unfold tiles
  apply (Nat.mul_le_mul_left (k^2) card_image_le).trans
  rw [card_sigma]
  simp only [card_range]
  rw [mul_sum]
  have h := a.budget hs k (a.mass/k+1)
  have hh : (∑ b ∈ range (a.mass/k+1), (a.spent k b n+k^2)) ≤
      2*m*a.mass^2+k*a.mass+k^2 := by
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
    linarith only [h,Nat.mul_le_mul_left k (Nat.div_mul_le_self a.mass k)]
  apply le_trans _ hh
  apply sum_le_sum
  intro b _
  rw [mul_add,mul_one,mul_comm]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

end Frame

end Sweep

end Directions
