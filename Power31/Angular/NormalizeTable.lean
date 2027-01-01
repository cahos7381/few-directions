/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SampleCost

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

namespace Table

variable {T : Table} {a n b m i : ℕ} {H : ℝ}

def normalise (T : Table) (a n : ℕ) : Table where
  X := T.X
  Y := T.Y
  x := T.x
  y := T.y
  v := T.v
  p := fun x => (T.p x - T.f a * T.v x) / (T.f (a+n) - T.f a)
  f := fun i => rel T.f a n (T.f i)
  left := T.left
  right := T.right
  bij := T.bij
  mono := fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub (T.mono h) le_rfl)
    (sub_nonneg.mpr (T.mono (Nat.le_add_right _ _)))
  normX := T.normX
  normY := T.normY
  wide := T.wide
  slope := by
    intro i
    rw [rel,←mul_div_assoc,←sub_div]
    congr 1
    linarith only [T.slope i]

theorem normalise_f (T : Table) (a n i : ℕ) :
    (T.normalise a n).f i = rel T.f a n (T.f i) := rfl

theorem normalise_E (T : Table) (a n b m : ℕ) :
    (T.normalise a n).E b m = T.E b m := rfl

theorem normalise_sample (h : T.Sample a n H) : (T.normalise a n).Sample a n H :=
  ⟨h.valid,h.pos,h.cap,h.balanced⟩

theorem normalise_rel (h : T.f a < T.f (a+n)) (b m i : ℕ) :
    rel (T.normalise a n).f b m ((T.normalise a n).f i) = rel T.f b m (T.f i) := by
  simp only [normalise_f,rel,←sub_div,sub_sub_sub_cancel_right]
  rw [div_div_div_cancel_right₀ (sub_pos.mpr h).ne']

theorem normalise_flat (h : T.f a < T.f (a+n)) (b m : ℕ) :
    flat (T.normalise a n).f b m = flat T.f b m := by
  unfold flat
  simp only [normalise_rel h]

end Table

end Directions.BandGap.Lift.Polar
