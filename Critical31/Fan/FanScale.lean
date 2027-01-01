/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Fan.FanGaps
public import Critical31.Spokes.CentrexDet

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-- An ordered fan with all adjacent quotient tables saturated. -/
structure ScaledFan (P : Finset ℂ) extends OrderedFan P where
  bal : Balanced P 0
  gaps : FanGaps toOrderedFan

namespace ScaledFan

variable {P : Finset ℂ} (C : ScaledFan P) {i j : ℤ} {a b : ℝ} {k l : ℕ}

def R (i : ℤ) := radii P (C.e i)
def u (i : ℤ) := value (C.R i) 0
def v (i : ℤ) := C.u (i+C.s)
def t (i : ℤ) := C.v i / C.u i
def m (i : ℤ) := min (C.u i) (C.v i)
def p (i : ℤ) := C.m i • C.e i
def A (i : ℤ) := (C.R i).image (fun x => x / C.u i)

theorem rpos (h : a ∈ C.R i) : 0 < a := radii_pos (C.ne _) h
theorem nonempty (i : ℤ) : (C.R i).Nonempty := C.live _
theorem rcard (i : ℤ) : 0 < (C.R i).card := card_pos.mpr (C.nonempty _)
theorem umem (i : ℤ) : C.u i ∈ C.R i := value_mem (C.rcard _)
theorem upos (i : ℤ) : 0 < C.u i := C.rpos (C.umem i)
theorem vpos (i : ℤ) : 0 < C.v i := C.upos _
theorem mpos (i : ℤ) : 0 < C.m i := lt_min (C.upos _) (C.vpos _)
theorem tpos (i : ℤ) : 0 < C.t i := div_pos (C.vpos i) (C.upos i)

theorem R_turn (i : ℤ) : C.R (i+C.s) = radii P (-C.e i) := by rw [R,C.turn]
theorem rcount (i : ℤ) : (C.R (i+C.s)).card = (C.R i).card := by
  rw [C.R_turn]
  exact radii_balance C.bal (C.ne _)
theorem v_turn (i : ℤ) : C.v (i+C.s) = C.u i := by
  unfold v u R
  rw [C.turn,C.turn,neg_neg]
theorem u_turn (i : ℤ) : C.u (i+C.s) = C.v i := rfl

theorem quot (i : ℤ) (hk : k < (C.R i).card) (hl : l < (C.R (i+1)).card) :
    value (C.R i) k / value (C.R (i+1+C.s)) l =
      value (C.R (i+C.s)) k / value (C.R (i+1)) l := by
  obtain ⟨V,h,h'⟩ := C.gaps.sat i
  rw [← C.R_turn] at h h'
  change Saturated (C.R i) (C.R (i+1+C.s)) V at h
  change Saturated (C.R (i+C.s)) (C.R (i+1)) V at h'
  have hk' := hk.trans_eq (C.rcount _).symm
  have hl' := hl.trans_eq (C.rcount _).symm
  apply idx_inj (h.hit _ (value_mem hk) _ (value_mem hl'))
    (h'.hit _ (value_mem hk') _ (value_mem hl))
  have ha := h.rank' hk hl'
  have hb := h'.rank' hk' hl
  rw [C.rcount] at ha
  omega

theorem t_next (i : ℤ) : C.t (i+1) = (C.t i)⁻¹ := by
  have h : C.u i / C.v (i+1) = C.v i / C.u (i+1) := C.quot i (C.rcard _) (C.rcard _)
  rw [div_eq_div_iff (C.vpos _).ne' (C.upos _).ne'] at h
  unfold t
  rw [inv_div,div_eq_div_iff (C.upos _).ne' (C.vpos _).ne',mul_comm]
  exact h.symm

theorem t_turn (i : ℤ) : C.t (i+C.s) = (C.t i)⁻¹ := by
  rw [t,C.v_turn,C.u_turn,t,inv_div]

theorem value_turn (i : ℤ) (hk : k < (C.R i).card) :
    value (C.R (i+C.s)) k / C.v i = value (C.R i) k / C.u i := by
  have h : value (C.R i) k / C.v (i+1) =
      value (C.R (i+C.s)) k / C.u (i+1) := C.quot i hk (C.rcard _)
  have h' : C.u i / C.v (i+1) = C.v i / C.u (i+1) := C.quot i (C.rcard _) (C.rcard _)
  rw [div_eq_div_iff (C.vpos _).ne' (C.upos _).ne'] at h h' ⊢
  apply mul_right_cancel₀ (C.upos (i+1)).ne'
  linear_combination value (C.R (i+C.s)) k * h' - C.v i * h

theorem A_turn (i : ℤ) : C.A (i+C.s) = C.A i := by
  ext x
  unfold A
  rw [mem_image,mem_image,C.u_turn]
  constructor
  · rintro ⟨a,ha,rfl⟩
    have hk := (idx_lt ha).trans_eq (C.rcount i)
    exact ⟨_,value_mem hk,by rw [← C.value_turn i hk,idx_value ha]⟩
  rintro ⟨a,ha,rfl⟩
  have hk := (idx_lt ha).trans_eq (C.rcount i).symm
  exact ⟨_,value_mem hk,by rw [C.value_turn i (idx_lt ha),idx_value ha]⟩

end ScaledFan

end Directions.Critical
