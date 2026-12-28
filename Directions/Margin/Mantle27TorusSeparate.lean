module

public import Directions.Margin.Mantle27TorusLift

/-!
# Quartic interpolation forces a large slice into a single sign
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic
namespace Lift

variable {m : ℕ} {s t : ℂ} {S T : Finset (ℂ × ℂ)} {R : Subring ℂ}
variable (A : Lift S m R)

def residue (s : ℂ) := C (4:ℂ)⁻¹ * (A.V - C s*A.Q^2)

theorem res_eval (s y : ℂ) :
    (A.residue s).eval y = (A.V.eval y-s*(A.Q.eval y)^2)/4 := by
  simp only [residue,eval_mul,eval_C,eval_sub,eval_pow]
  ring

theorem res_deg (s : ℂ) : (A.residue s).natDegree ≤ 4 := by
  have hq := A.qd
  have hv := A.vd
  unfold residue
  compute_degree
  omega

theorem res_integral (h : Slice S m t) (hc : 8 < S.card)
    (p : ℂ × ℂ) (hp : p ∈ S) :
    (A.residue (p.1^m)).eval p.2 ∈ R := by
  have hy := h.ym hp
  have hq := A.integral h hc p hp
  have hr := R.mul_mem hq (A.ext hy.2.1)
  have hi : (A.P p.1)⁻¹ ∈ R := by
    rw [show p.2⁻¹ = (A.P p.1*A.Q.eval p.2)⁻¹ by rw [A.rel p hp],mul_inv_rev,
      mul_inv_cancel_left₀
      (right_ne_zero_of_mul ((A.rel p hp).trans_ne hy.2.2))] at hr
    exact hr
  have hP := A.good p hp hi
  have hn' := left_ne_zero_of_mul ((A.moved p hp).trans_ne (pow_ne_zero 2 hy.2.2))
  have he : (A.residue (p.1^m)).eval p.2 =
      ((A.P p.1)^2-p.1^m*A.P' p.1)/4 * (A.Q.eval p.2)^2 * (A.P' p.1)⁻¹ := by
    rw [res_eval]
    apply mul_right_cancel₀ hn'
    rw [mul_assoc _ (A.P' p.1)⁻¹ _,inv_mul_cancel₀ hn',mul_one]
    have hh := congrArg (fun z : ℂ => z^2) (A.rel p hp)
    change (A.P p.1 * A.Q.eval p.2)^2 = p.2^2 at hh
    linear_combination (A.moved p hp)/4-hh/4
  rw [he]
  exact R.mul_mem (R.mul_mem (A.congr p hp) (R.pow_mem hq _)) hP

theorem exclude (h : Slice S m t) (hc : 8 < S.card)
    (p : ℂ × ℂ) (hp : p ∈ S) :
    (A.residue (-(p.1^m))).eval p.2 ∉ R := by
  intro hneg
  have hpos := A.res_integral h hc p hp
  have hy := h.ym hp
  have hp' := A.mem p hp
  have hs := h.left p hp
  have hm : p.1^m ∈ R := by
    rcases hs with he|he
    · rw [he]
      exact R.one_mem
    rw [he]
    exact R.neg_mem R.one_mem
  have hh : (2:ℂ)⁻¹ =
      ((A.residue (-(p.1^m))).eval p.2 - (A.residue (p.1^m)).eval p.2) *
        p.1^m * (A.P p.1)^2 * (p.2⁻¹)^2 := by
    rw [res_eval,res_eval]
    calc
      _ = (2:ℂ)⁻¹ * (p.1^m)^2 * (A.P p.1*A.Q.eval p.2*p.2⁻¹)^2 := by
        rw [Frame.sq_sign hs,A.rel p hp,mul_inv_cancel₀ hy.2.2]
        ring
      _ = _ := by ring
  exact A.half (by
    rw [hh]
    exact R.mul_mem (R.mul_mem (R.mul_mem (R.sub_mem hneg hpos) hm)
      (R.pow_mem hp' _)) (R.pow_mem (A.ext hy.2.1) _))

include A in
theorem same (h : Slice S m t) (ht : T ⊆ S)
    (hc : 8 < T.card) (hs : ∀ p ∈ T, p.1^m = s) :
    ∀ p ∈ S, p.1^m = s := by
  have hn := hc.trans_le (card_le_card ht)
  have hd := A.res_deg s
  have hu := h.interpolate A.ext ht (A.residue s) (by omega)
    (fun p hp => by rw [← hs p hp]; exact A.res_integral h hn p (ht hp))
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < T.card by omega)
  have hq' : Sign s := hs q hq ▸ h.left q (ht hq)
  intro p hp
  have ht' : (p.1^m)^2 = s^2 := (Frame.sq_sign (h.left p hp)).trans (Frame.sq_sign hq').symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht' with he|he
  · exact he
  exact False.elim (A.exclude h hn p hp (by rw [he,neg_neg]; exact hu p hp))

include A in
theorem sixteen (h : Slice S m t)
    (hc : ∀ s : ℂ, Sign s → (∀ p ∈ S, p.1^m = s) → S.card ≤ 16) :
    S.card ≤ 16 := by
  let T := S.filter (fun p => p.1^m = 1)
  let U := S.filter (fun p => ¬p.1^m = 1)
  by_cases ht : 8 < T.card
  · exact hc 1 (.inl rfl) (A.same h (filter_subset ..) ht
      (fun p hp => (mem_filter.mp hp).2))
  by_cases hu : 8 < U.card
  · exact hc (-1) (.inr rfl) (A.same h (filter_subset ..) hu
      (fun p hp => (h.left p (mem_filter.mp hp).1).resolve_left (mem_filter.mp hp).2))
  have hcard : T.card+U.card=S.card :=
    card_filter_add_card_filter_not (s:=S) (fun p => p.1^m = 1)
  omega

end Lift
end Dyadic

end Directions.Biquad
