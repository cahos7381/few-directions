/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalPoleRow
/-!
# Propagating a one-step change of coordinates along an integer action
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Function
open scoped Classical

namespace Directions.BandGap.Lift.Pole

open Rank
variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [NormedField E]

def Step (T : Average.Axis Ω) (e : Ω → ℤ → ℤ → ℤ) (f : Ω → ℤ → E)
    (ω : Ω) (t : ℤ) : Prop :=
  ∃ a b : E, a ≠ 0 ∧ ∀ i, f (T.move t ω) (e ω t i) = a*f ω i + b

theorem propagate {T : Average.Axis Ω} (ht : T.Preserves μ)
    {e : Ω → ℤ → ℤ → ℤ} {f : Ω → ℤ → E}
    (h₀ : ∀ ω i, e ω 0 i = i)
    (he : ∀ ω t j i, e (T.move t ω) j (e ω t i) = e ω (t+j) i)
    (h : ∀ᵐ ω ∂μ, Step T e f ω 1) (t : ℤ) : ∀ᵐ ω ∂μ, Step T e f ω t := by
  have hn : ∀ᵐ ω ∂μ, Step T e f ω (-1) := by
    filter_upwards [(ht (-1)).quasiMeasurePreserving.ae h] with ω hw
    obtain ⟨a,b,ha,hh⟩ := hw
    refine ⟨a⁻¹,-a⁻¹*b,inv_ne_zero ha,fun i => ?_⟩
    have hx := hh (e ω (-1) i)
    rw [← T.add,add_neg_cancel,T.zero,he,neg_add_cancel,h₀] at hx
    rw [hx,mul_add,inv_mul_cancel_left₀ ha,neg_mul,add_neg_cancel_right]
  have comp {t j : ℤ} (hx : ∀ᵐ ω ∂μ, Step T e f ω t)
      (hy : ∀ᵐ ω ∂μ, Step T e f ω j) :
      ∀ᵐ ω ∂μ, Step T e f ω (t+j) := by
    filter_upwards [hx,(ht t).quasiMeasurePreserving.ae hy] with ω hp hq
    obtain ⟨a,b,ha,ha'⟩ := hp
    obtain ⟨c,d,hc,hc'⟩ := hq
    refine ⟨c*a,c*b+d,mul_ne_zero hc ha,fun i => ?_⟩
    rw [← he,add_comm t j,T.add,hc',ha']
    ring
  induction t using Int.induction_on with
  | zero => exact Eventually.of_forall fun ω => ⟨1,0,one_ne_zero,fun i => by
      rw [T.zero,h₀,one_mul,add_zero]⟩
  | succ n ih => exact comp ih h
  | pred n ih => exact comp ih hn

theorem time_steps {F : Flow Ω} (hr : F.Stationary μ) {v s : Ω → ℤ → E}
    (h : ∀ᵐ ω ∂μ,
      (∃ a b : E, a ≠ 0 ∧ ∀ i, v (F.time.pos ω) (F.rank ω 1 i) = a*v ω i + b) ∧
      (∃ a b : E, a ≠ 0 ∧ ∀ j, s (F.time.pos ω) j = a*s ω (1+j) + b)) (t : ℤ) :
    ∀ᵐ ω ∂μ, Step F.time F.rank v ω t ∧
      Step F.time (fun _ k i => i-k) s ω t := by
  apply Eventually.and (propagate hr.time F.initial F.temporal (h.mono fun _ hw => hw.1) t)
  refine propagate hr.time (fun ω i => sub_zero _) (fun _ _ _ _ => by omega) ?_ t
  filter_upwards [h] with ω hw
  obtain ⟨a,b,ha,hh⟩ := hw.2
  exact ⟨a,b,ha,fun i => by rw [show F.time.move 1 = F.time.pos from rfl,hh,add_sub_cancel]⟩

omit [MeasurableSpace Ω] in
theorem recentered {F : Flow Ω} {s : Ω → ℤ → E} {ω : Ω} {t : ℤ}
    (h : Step F.time (fun _ k i => i-k) s ω t) (hz : s (F.time.move t ω) 0 = 0) :
    ∃ a : E, a ≠ 0 ∧ ∀ j, s ω (t+j) - s ω t = a*s (F.time.move t ω) j := by
  obtain ⟨a,b,ha,he⟩ := h
  have h₀ := he t
  simp only [sub_self,hz] at h₀
  refine ⟨a⁻¹,inv_ne_zero ha,fun j => ?_⟩
  have hj := he (t+j)
  simp only [add_sub_cancel_left] at hj
  rw [hj,eq_neg_of_add_eq_zero_right h₀.symm]
  field_simp
  ring

end Directions.BandGap.Lift.Pole
