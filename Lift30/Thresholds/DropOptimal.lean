/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropOrder
/-!
# Uniqueness of the optimal order at all smaller layer counts
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Literal

variable {p k j t u d : ℕ}

/-- A different feasible period at any earlier jump lies in the same
interval of excluded orders as at the last jump. -/
theorem earlier (hp : 0 < p) (hq : p ≤ k+1)
    (ha : Allowed (p*t) ((2*p-1)*t) u) (hu : u ≠ t) :
    (k+1)*t ≤ k*u ∧ u ≤ 2*((k+1)*t) := by
  have ⟨hm,hM⟩ := ha.bounds
  have hpt := Nat.le_mul_of_pos_left t hp
  have htop := Nat.mul_le_mul_right t hq
  rw [Nat.sub_mul,one_mul,mul_assoc] at hm hM
  have htu : t < u := by omega
  refine ⟨?_,by omega⟩
  obtain ⟨j,hj,hs,hc⟩ := ha
  have hlt : j < p := by
    by_contra! h
    have h' := Nat.mul_le_mul_right u (show 2*p-1 ≤ 2*j-1 by omega)
    exact (Nat.mul_lt_mul_of_pos_left htu (by omega : 0 < 2*p-1)).not_ge (h'.trans hc)
  have hjp := Nat.mul_le_mul_right u (show j≤p-1 by omega)
  have hd := Nat.mul_le_mul_right (u-t) (show p-1≤k by omega)
  rw [Nat.mul_sub,Nat.mul_sub,Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at hd
  rw [Nat.sub_mul,one_mul] at hjp
  have hku := Nat.mul_le_mul_left k htu.le
  rw [add_mul,one_mul]
  omega

theorem Narrow.unique (h : Narrow k ((k+1)*t) d) (hp : 0 < p) (hq : p ≤ k+1)
    (ha : Allowed (p*t) ((2*p-1)*t) u) (hd : u.totient ≤ 2*d) : u=t := by
  by_contra hu
  have ⟨h₁,h₂⟩ := earlier hp hq ha hu
  exact (h u h₁ h₂).not_ge hd

theorem Narrow.optimal (h : Narrow k ((k+1)*t) d) (he : 2*d=t.totient)
    (hp : 0 < p) (hq : p ≤ k+1) :
    Stair.Optimal (p*t) ((2*p-1)*t) d := by
  refine ⟨t,⟨p,hp,le_rfl,le_rfl⟩,he,?_⟩
  intro u hu
  by_cases hm : u.totient ≤ 2*d
  · exact (h.unique hp hq hu hm) ▸ le_rfl
  omega

theorem Narrow.exact_count (h : Narrow k ((k+1)*t) d) (hp : 0 < p) (hq : p ≤ k+1)
    (hr : Reduces FrameCount (p*t) ((2*p-1)*t))
    {P : Finset ℂ} {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
    (hg : General P) (hf : Over K P) (hn : P.card = p*t)
    (hd : Module.finrank ℚ K ≤ d) (hm : (lines P).card ≤ (2*p-1)*t) :
    (lines P).card = (2*p-1)*t := by
  have hs := hr K _ hm ⟨P,hn,no_three_iff.mpr hg,hf,card_slopes _⟩
  obtain ⟨u,ha,hφ⟩ := possible hs le_rfl
  have ha' : Allowed (p*t) ((2*p-1)*t) u := by
    obtain ⟨j,hj,h₁,h₂⟩ := ha
    exact ⟨j,hj,h₁,h₂.trans hm⟩
  have hu := h.unique hp hq ha' (by omega)
  rw [hu] at ha
  have hw := ha.bounds.1
  rw [Nat.sub_mul,one_mul,mul_assoc] at hm ⊢
  omega

theorem edge_bound (hp : 0 < p) (hq : p ≤ k+1) :
    (((2*p-1)*t:ℕ):ℝ) ≤ edge (k+1)*(p*t:ℕ) := by
  have hq' : (p:ℝ) ≤ (k+1:ℕ) := by exact_mod_cast hq
  have he : edge p ≤ edge (k+1) :=
    sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hq') _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity))
  rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤2*p),Nat.cast_mul]
  push_cast
  unfold edge
  field_simp
  linarith

end Directions.BandGap.Lift.Drop
