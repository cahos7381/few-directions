module

public import Directions.Staircase.Stair28Law

/-!
# Only the next complete layer can cross a step boundary
-/

@[expose] public section
noncomputable section

open Finset Complex Filter
open scoped Topology Classical

namespace Directions
open Arithmetic Literal Wiring.Sectors
namespace Arithmetic.Stair

variable {P V : Finset ℂ} {K : IntermediateField ℚ ℝ} {n m M k t h q d : ℕ}

variable {α : ℝ}

/-- The kth threshold in the direction ratio. -/
def edge (k : ℕ) := 2 - 1/(k:ℝ)

theorem edge_less (hk : 0<k) : edge k < 2 :=
  sub_lt_self _ (by positivity)

theorem edge_one (hk : 0<k) : 1 ≤ edge k := by
  have hp : (1:ℝ)≤k := by exact_mod_cast (show 1≤k from hk)
  have := (div_le_iff₀ (show (0:ℝ)<k by positivity)).mpr (show (1:ℝ) ≤ 1*k by linarith)
  unfold edge
  linarith

theorem edge_mono (hk : 0<k) : edge k < edge (k+1) := by
  have ht : (k:ℝ)<(k+1:ℕ) := by simp
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) ht) _

theorem fit (ha : 1≤α) : n≤budget α n := by
  exact Nat.le_floor (le_mul_of_one_le_left (by positivity) ha)

theorem ceiling (ha : 1≤α) : (budget α n:ℝ)≤α*n :=
  Nat.floor_le (mul_nonneg (by linarith) (by positivity))

theorem enough (ha : 1≤α) (hb : α<2) : ∀ᶠ n : ℕ in atTop, budget α n + 7 ≤ 2*n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (7/(2-α))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' := hN.trans_le (Nat.cast_le.mpr hn)
  have ht := (div_lt_iff₀ (by linarith : (0:ℝ)<2-α)).mp hn'
  exact_mod_cast (show (budget α n:ℝ)+7 ≤ 2*n by linarith [ceiling (n:=n) ha])

theorem left (hk : 0<k) (ha : 1≤α) (hb : α≤edge (k+1))
    (hn : 0<n) (hw : Allowed n (budget α n) t) :
    n ≤ k*t ∨ α=edge (k+1) ∧ n=(k+1)*t := by
  have hp : (0:ℝ)<(k+1:ℕ) := by positivity
  have ht : ((k+1:ℕ):ℝ)*α ≤ 2*(k+1:ℕ)-1 := by
    have he : ((k+1:ℕ):ℝ)*edge (k+1) = 2*(k+1:ℕ)-1 := by
      unfold edge
      field_simp
    exact (mul_le_mul_of_nonneg_left hb hp.le).trans he.le
  have htop := mul_le_mul_of_nonneg_left (ceiling (n:=n) ha) hp.le
  have hz : (k+1)*budget α n + n ≤ 2*((k+1)*n) := by
    have he := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) n)
    exact_mod_cast (show ((k+1:ℕ):ℝ)*budget α n + n ≤ 2*((k+1:ℕ)* (n:ℝ))
      by linarith only [htop,he])
  have hl := hw.bounds.1
  obtain ⟨q,hq,hv,hu⟩ := hw
  apply or_iff_not_imp_left.mpr
  intro hx
  have hq' : k+1≤q := by
    by_contra! h
    exact hx (hv.trans (Nat.mul_le_mul_right _ (by omega)))
  have hs : (k+1)*t ≤ q*t := Nat.mul_le_mul_right _ hq'
  rw [Nat.sub_mul,one_mul,mul_assoc] at hu
  have h₁ : n ≤ (k+1)*t := by
    have he := Nat.mul_le_mul_left (k+1) hl
    rw [mul_add,mul_left_comm (k+1) 2] at he
    omega
  have h₂ : (k+1)*t ≤ n := by
    have he := Nat.mul_le_mul_left (k+1) (show 2*((k+1)*t)≤budget α n+t by omega)
    rw [mul_add,mul_left_comm (k+1) 2] at he
    have hd := Nat.mul_le_mul_left k h₁
    rw [Nat.add_mul (k:ℕ) 1 n] at hz
    rw [Nat.add_mul k 1 ((k+1)*t)] at he
    omega
  have h₃ := le_antisymm h₁ h₂
  have he := Nat.mul_le_mul_left (k+1) hl
  rw [mul_add,mul_left_comm (k+1) 2] at he
  have hu' : (2*((k+1:ℕ)*(n:ℝ))) ≤ ((k+1:ℕ):ℝ)*budget α n + n := by
    exact_mod_cast (show 2*((k+1)*n) ≤ (k+1)*budget α n+n by omega)
  refine ⟨le_antisymm hb ?_,h₃⟩
  have hpn : (0:ℝ)<n := by positivity
  apply le_of_mul_le_mul_right _ hpn
  apply le_of_mul_le_mul_left _ hp
  have hed : ((k+1:ℕ):ℝ)*edge (k+1)=2*(k+1:ℕ)-1 := by
    unfold edge
    field_simp
  rw [←mul_assoc,hed]
  linarith only [hu',htop]

theorem room {h : ℕ} (hk : 0<k) (hl : (1/(k:ℝ))*n ≤ h)
    (hu : (h:ℝ)≤(α/(2*k-1))*n) : Allowed n (budget α n) h := by
  have hp : (0:ℝ)<k := by positivity
  have hr : (1:ℝ)≤k := by exact_mod_cast hk
  have ht : 0<2*(k:ℝ)-1 := by linarith
  rw [div_mul_eq_mul_div,one_mul] at hl
  rw [div_mul_eq_mul_div] at hu
  refine ⟨k,hk,?_,Nat.le_floor ?_⟩
  · exact_mod_cast (show (n:ℝ)≤k*h by linarith [(div_le_iff₀ hp).mp hl])
  rw [Nat.cast_mul,Nat.cast_sub (show 1≤2*k by omega)]
  push_cast
  linarith [(le_div_iff₀ ht).mp hu]

theorem room_pos (hk : 0<k) (ha : edge k<α) :
    0 < α/(2*k-1)-1/(k:ℝ) := by
  have hp : (0:ℝ)<k := by positivity
  have hr : (1:ℝ)≤k := by exact_mod_cast hk
  have ht : 0<2*(k:ℝ)-1 := by linarith
  unfold edge at ha
  rw [sub_pos,div_lt_div_iff₀ hp ht]
  linarith [(lt_div_iff₀ hp).mp (show (2:ℝ)-α<1/k by linarith)]

end Arithmetic.Stair
end Directions
