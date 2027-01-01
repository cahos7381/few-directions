/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCBoxMoves
public import Profile31.Local.LCAsymptotic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! A finite inequality for several independent translations. -/

open Real
open IntermediateField
variable {d H n D P : ℕ} {q : ℂ} {v : Fin d → ℂ}

variable {A : Finset ℂ} {e r c : ℕ}

theorem block_many (C : Coordinates q v)
    (F : Frame q n D ((n+1)^c) (offsets q H n)) (hD : 0<D) (hH : 2≤H)
    (hM : weightedMass q ^ n ≤ ((digits H q n).card:ℝ))
    (ha : A.Nonempty) (hd : Action A e q) (hs : ∀ i, Step A r (v i)) :
    (A.card:ℝ)*(n*(d*log (weightedMass q)) -
      (log ((D^d:ℕ):ℝ) + ((c*d:ℕ):ℝ)*log (n+1:ℝ) + (D^d:ℕ))) ≤
      (n:ℝ)*(e*(log A.card+(D^d:ℕ)) + ((digits H q n).card^d:ℕ)*d*(H*(r:ℝ)+4*e)) := by
  have ho : ∀ x∈offsets q H n, x∈ℚ⟮q⟯ := fun _ h => offsets_field h
  have hb : (boxPoints v (offsets q H n)).Nonempty := by
    rw [←card_pos,C.box_count ho]
    exact pow_pos (card_pos.mpr (offset_nonempty _ hH n)) _
  have hh := (C.product F ho).finite_bound hb (by positivity) (by positivity) ha hd
    (shifts_box hd hs H n)
  obtain ⟨_,hq,_⟩ := hd
  have hp := zero_lt_one.trans_le (Height.one_le_mass q)
  have hm := log_le_log (pow_pos hp n) hM
  rw [log_pow] at hm
  rw [C.box_count ho,offset_count hq,←pow_mul,Nat.cast_pow (n+1),log_mul (by positivity)
    (by positivity),log_pow,Nat.cast_pow (digits H q n).card,log_pow] at hh
  push_cast at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left hm (show 0≤(A.card:ℝ)*d by positivity)]

end LocalSize

end ComplexGap

end Directions.Critical
