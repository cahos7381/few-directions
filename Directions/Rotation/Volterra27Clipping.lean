module

public import Directions.Rotation.Volterra27Benefit

/-!
# A pointwise CDF comparison for clipped tail masses
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

variable {p n u v K : Measure ℝ}

/-- The energy of this measure differs from four times the benefit of the
two tails by a constant depending only on the middle measure K. -/
def lifted (p n K : Measure ℝ) := (p+n)+(p+n)+K

instance [IsFiniteMeasure p] [IsFiniteMeasure n] [IsFiniteMeasure K] :
    IsFiniteMeasure (lifted p n K) := by unfold lifted; infer_instance

/-- Compare a given side with an outer tail of adjusted mass. When all of
the outer tail is already present, compare the total masses instead. -/
def Outer (n v : Measure ℝ) (I : Set ℝ) : Prop :=
  n.real I ≤ v.real I ∨ v.real I = mass v

/-- Conditions under which the left and right CDFs of the modified measure
are closer to half the total mass. The old remainder is p+n and the
clipped outer tails are u+v. -/
structure Clipping (p n u v K : Measure ℝ) : Prop where
  same : mass p + mass n = mass u + mass v
  up : 2*mass u ≤ 2*mass v + mass K
  down : 2*mass v ≤ 2*mass u + mass K
  up_eq : mass p ≤ mass u ∨ 2*mass u = 2*mass v + mass K
  down_eq : mass n ≤ mass v ∨ 2*mass v = 2*mass u + mass K
  left : ∀ s : ℝ, Outer n v (Iic s)
  right : ∀ s : ℝ, Outer p u (Ioi s)
  first : ∀ s : ℝ, p.real (Iic s) = 0 ∨ (v.real (Iic s) = mass v ∧ K.real (Iic s) = mass K)
  last : ∀ s : ℝ, n.real (Ioi s) = 0 ∨ (u.real (Ioi s) = mass u ∧ K.real (Ioi s) = mass K)

variable [IsFiniteMeasure p] [IsFiniteMeasure n] [IsFiniteMeasure u] [IsFiniteMeasure v]
  [IsFiniteMeasure K]

theorem lifted_mass (p n K : Measure ℝ) [IsFiniteMeasure p] [IsFiniteMeasure n]
    [IsFiniteMeasure K] : mass (lifted p n K) = 2*mass p + 2*mass n + mass K := by
  simp only [lifted,mass_add]
  ring

theorem lifted_apply (p n K : Measure ℝ) [IsFiniteMeasure p] [IsFiniteMeasure n]
    [IsFiniteMeasure K] (I : Set ℝ) :
    (lifted p n K).real I = 2*p.real I + 2*n.real I + K.real I := by
  rw [lifted,measureReal_add_apply,measureReal_add_apply,measureReal_add_apply]
  ring

theorem outer_one_side {I : Set ℝ}
    (hd : 2*mass u ≤ 2*mass v + mass K)
    (he : mass n ≤ mass v ∨ 2*mass v = 2*mass u + mass K)
    (ho : Outer n v I)
    (hs : p.real I = 0 ∨ (v.real I = mass v ∧ K.real I = mass K)) :
    (lifted p n K).real I ≤ (lifted u v K).real I ∨
      mass (lifted u v K) ≤ 2 * (lifted u v K).real I := by
  rw [lifted_apply, lifted_apply, lifted_mass]
  have hu : 0 ≤ u.real I := measureReal_nonneg
  have hk : 0 ≤ K.real I := measureReal_nonneg
  rcases hs with hp | ⟨hv,hk'⟩
  · rcases ho with hv | hv
    · left; linarith only [hp,hv,hu]
    rcases he with h | h
    · have h' : n.real I ≤ mass n := measureReal_mono (subset_univ _)
      left; linarith only [hu,hp,hv,h,h']
    right; linarith only [hu,hk,hv,h]
  right; linarith only [hv,hk',hu,hd]

theorem closer_product {a b A B : ℝ} (he : a+b = A+B)
    (ha : a ≤ A ∨ A+B ≤ 2*A) (hb : b ≤ B ∨ A+B ≤ 2*B) :
    a*b ≤ A*B := by
  rcases lt_trichotomy A B with h|h|h
  · have ha' : a ≤ A := ha.resolve_right (by linarith)
    linarith only [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr (ha'.trans h.le)),
      congrArg (fun v => a*v) he]
  · linarith only [sq_nonneg (a-A),congrArg (fun v => a*v) he,
      congrArg (fun v => A*v) h,congrArg (fun v => a*v) h]
  have hb' : b ≤ B := hb.resolve_right (by linarith)
  linarith only [mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr (hb'.trans h.le)),
    congrArg (fun v => b*v) he]

theorem Clipping.lane_le (h : Clipping p n u v K) (s : ℝ) :
    lane (lifted p n K) s ≤ lane (lifted u v K) s := by
  unfold lane
  have h₁ := outer_one_side h.up h.down_eq (h.left s) (h.first s)
  have h₂ := outer_one_side h.down h.up_eq (h.right s) (h.last s)
  rw [show lifted n p K = lifted p n K by unfold lifted; rw [add_comm n],
    show lifted v u K = lifted u v K by unfold lifted; rw [add_comm v]] at h₂
  apply closer_product
  · rw [halves,halves,lifted_mass,lifted_mass]
    linarith only [h.same]
  · rw [halves]; exact h₁
  · rw [halves]; exact h₂

end Directions.Volterra
