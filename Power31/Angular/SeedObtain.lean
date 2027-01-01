/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SeedIntervals

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {T : Table} {a n i j w J : ℕ} {r K θ α β W δ : ℝ}

theorem four_blocks (hβ : β = α/(↑(2*J+1:ℕ):ℝ))
    (hn : 1 ≤ β*n) (hl : 8*α*n ≤ (j:ℝ)-i) :
    ∃ m w : ℕ, w = (2*J+1)*m ∧ α*n ≤ w ∧ β*n ≤ m ∧ i+4*w ≤ j := by
  let R := 2*J+1
  let m := ⌊β*n⌋₊+1
  have hp : (0:ℝ) < R := by unfold R;positivity
  have he : R*β=α := by rw [hβ];exact mul_div_cancel₀ _ hp.ne'
  have hh : β*n ≤ m := by unfold m; rw [Nat.cast_succ];exact (Nat.lt_floor_add_one _).le
  have ht : (m:ℝ) ≤ 2*(β*n) := by
    unfold m
    rw [Nat.cast_succ]
    linarith only [hn,Nat.floor_le (by linarith : 0 ≤ β*n)]
  have hm : α*n ≤ (↑(R*m:ℕ):ℝ) := by
    rw [Nat.cast_mul,←he,mul_assoc]
    exact mul_le_mul_of_nonneg_left hh hp.le
  have hu := mul_le_mul_of_nonneg_left ht hp.le
  have hv : (i:ℝ) + 4*(R*m:ℝ) ≤ j := by
    linarith only [hu,hl,congrArg (fun z : ℝ => n*z) he]
  exact ⟨m,R*m,rfl,hm,hh,by exact_mod_cast hv⟩

theorem Transfers.seed (h : Transfers T a n K θ) (hK : 0 ≤ K) (hn : 0 < n)
    (hα : 0 < α) (hj : K < J*α) (hβ : β = α/(↑(2*J+1:ℕ):ℝ))
    (hθ : θ ≤ β) (hN : 1 ≤ β*n) (hf : T.Fine a n δ) (hd : δ < α)
    (hi : a ≤ i) (hu : j ≤ a+n) (hl : 8*α*n ≤ (j:ℝ)-i) :
    Seed T a n β (T.f j-T.f i) := by
  have hb : β ≤ α := by
    rw [hβ]
    exact div_le_self hα.le (by exact_mod_cast (show 1 ≤ 2*J+1 by omega))
  obtain ⟨m,w,hw,hα',hβ',hij⟩ := four_blocks hβ hN hl
  have ht := (mul_lt_mul_of_pos_right hd (Nat.cast_pos.mpr hn)).trans_le hα'
  rcases le_total (T.f (i+2*w)-T.f (i+w)) (T.f (i+3*w)-T.f (i+2*w)) with hh|hh
  · have hr := hf.strict_span (show Inside a n (i+w) w from ⟨by omega,by omega⟩) ht
    apply seed_right (i:=i+w) h hK hθ hb hj hn (by omega) (by omega) hw hα' hβ' hr
    · rw [show i+w+w=i+2*w by omega,show i+w+2*w=i+3*w by omega]
      exact hh
    exact sub_le_sub (T.mono (by omega)) (T.mono (by omega))
  have hr := hf.strict_span (show Inside a n (i+2*w) w from ⟨by omega,by omega⟩) ht
  rw [show i+2*w+w=i+3*w by omega] at hr
  exact seed_left h hK hθ hb hj hn hi (by omega) hw hα' hβ' hr hh
    (sub_le_sub (T.mono (by omega)) le_rfl)

end Directions.BandGap.Lift.Polar
