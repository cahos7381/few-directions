module

public import Addenda.Configurations.SpanClassEscape

/-!
# Transporting the short shifts and choosing the correct square root
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Span

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise
open Turn.DoubleArc

theorem forward (q e : ℕ) (w : ℂ) : travels (trim w q e) (w^2) := by
  refine ⟨w^(2*q),w^(2*(q+e)+1),?_⟩
  intro z hz hn
  obtain ⟨i,hi,rfl⟩ := in_trim.mp hz
  have h : ¬marked q e (2+i) := fun h => hn (in_trim.mpr ⟨_,h,pow_add ..⟩)
  unfold marked at hi h
  rcases (show i=2*q ∨ i=2*(q+e)+1 by omega) with h|h
  · exact .inl (by rw [h])
  exact .inr (by rw [h])

theorem backward (q e : ℕ) (hw : w≠0) : travels (trim w q e) (w^2)⁻¹ := by
  refine ⟨w^0,w^(2*e+3),?_⟩
  intro z hz hn
  obtain ⟨i,hi,rfl⟩ := in_trim.mp hz
  have h : ¬(2≤ i ∧ marked q e (i-2)) := by
    rintro ⟨hl,h⟩
    apply hn
    exact in_trim.mpr ⟨_,h,by
      apply mul_left_cancel₀ (pow_ne_zero 2 hw)
      rw [mul_inv_cancel_left₀ (pow_ne_zero _ hw),←pow_add,Nat.add_sub_of_le hl]⟩
  unfold marked at hi h
  rcases (show i=0 ∨ i=2*e+3 by omega) with h|h
  · exact .inl (by rw [h])
  exact .inr (by rw [h])

theorem travels.image (h : travels S t) (a : ℂ) : travels (S.image (a*·)) t := by
  obtain ⟨x,y,h⟩ := h
  refine ⟨a*x,a*y,?_⟩
  intro z hz hn
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  have h' : t*z∉S := fun h => hn (mem_image.mpr ⟨_,h,mul_left_comm ..⟩)
  exact (h _ hz' h').imp (congrArg (a*·)) (congrArg (a*·))

theorem Piece.inv (o : Piece w q e N) : Piece w⁻¹ q e N := by
  refine ⟨o.start,o.gap,o.host,IsPrimitiveRoot.inv_iff.mpr o.step.1,?_⟩
  rw [angle,abs_arg_inv]
  exact o.step.2

theorem Piece.negative (o : Piece w q e N) : w.re<0 := by
  have hq := o.start
  have hn := o.host
  have hv := o.step.2
  have h₂ : pi/2<angle w := by
    by_contra! hh
    have hl : (2:ℝ)≤↑(2*(q+e)+1:ℕ) := by exact_mod_cast (show 2≤2*(q+e)+1 by omega)
    have := mul_le_mul hl (show pi/2≤pi-angle w by linarith) (by positivity) (by positivity)
    linarith
  have hb := ((large_step o.step.1 (show 3≤N by omega)).range o.unit le_rfl).2
  rw [←cos_angle o.unit,←Real.cos_pi_div_two]
  exact (cos_order (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hb.le).mpr h₂

theorem same_negative (ha : g.re<0) (hb : w.re<0) (h : g^2=w^2) : g=w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he|he
  · exact he
  rw [he,neg_re] at ha;linarith

theorem Piece.pin (o : Piece w q e N) (u : Piece g q e N) (he : 1≤e)
    (ha : (trim w q e).image (c*·)=trim g q e) : w=g ∨ w=g⁻¹ := by
  have hp : (w^2)^N=1 := by rw [←pow_mul,mul_comm,pow_mul,o.step.1.pow_eq_one,one_pow]
  have hn : w^2≠1 := o.long _ (by omega) (by have := o.start;have := o.host;omega)
  have h₁ := (forward q e w).image c
  have h₂ := (backward q e o.nz).image c
  rw [ha] at h₁ h₂
  rcases u.only_two he hp hn h₁ h₂ with h|h
  · exact .inl (same_negative o.negative u.negative h)
  rw [←inv_pow] at h
  exact .inr (same_negative o.negative u.inv.negative h)

end Turn.Span

end Directions
