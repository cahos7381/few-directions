module

public import Directions.Margin.Mantle27TorusEvenTest

/-!
# Large slices with even linear coefficient force a negative first sign
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad

variable (Q : Quad) {m : ℕ} {s t x y a b c : ℂ} {S : Finset (ℂ × ℂ)}

theorem large_side (hm : Odd m) (ht : Sign t)
    (hi : Q.Integral) (hh : Q.e/2 ∈ O)
    (hx : ∀ p ∈ S, Sign (p.1^m))
    (hy : ∀ p ∈ S, p.2^m = t)
    (he : Q.QuarticLaw m S a b c)
    (hc : 12 < S.card) :
    (∀ p ∈ S, p.1^m = -1) ∧ ∀ z ∈ O, (Q.quarticTest a b c (-1) t).eval z ∈ O := by
  obtain ⟨s,hs,T,hT,hc',ht'⟩ := larger (T:=S) (fun p => p.1^m) hx
  have hg (z) (hz : z ∈ O) : (Q.quarticTest a b c s t).eval z ∈ O :=
    Q.even_all hm ht hs hi hh ht' (fun p hp => hy p (hT hp))
      (fun p hp => he p (hT hp)) (by omega) hz
  have hall (p) (hp : p ∈ S) : p.1^m = s := by
    have hsq := (Frame.sq_sign (hx p hp)).trans (Frame.sq_sign hs).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
    · exact h
    obtain ⟨hy₁,hy₂,hy₃⟩ := signed_mem hm.pos (hy p hp) ht
    have hh := Q.test_mem hm hi (hx p hp) (show Sign (p.2^m) by rw [hy p hp];exact ht)
      (he p hp).2 (he p hp).1
    rw [hy p hp] at hh
    have hr : P p.1*Q.poly.eval p.2=p.2 := (he p hp).2
    have hn := right_ne_zero_of_mul (hr.trans_ne hy₃)
    have hu : (Q.poly.eval p.2)⁻¹ ∈ O := by
      have hu := O.mul_mem (P_integral hm (hx p hp)) hy₂
      rw [← hr,mul_inv,← mul_assoc,mul_inv_cancel₀ (left_ne_zero_of_mul (hr.trans_ne hy₃)),
        one_mul] at hu
      exact hu
    exact False.elim (Q.test_absent hh (hx p hp) hu hn
      (by rw [h,neg_neg];exact hg _ hy₁))
  rcases hs with rfl|rfl
  swap
  · exact ⟨hall,hg⟩
  have hp (p) (h : p ∈ S) : p.1 ≠ 0 := (signed_mem hm.pos rfl (hx p h)).2.2
  have hsc : Scaled S Prod.fst Prod.snd m 1 t := by
    intro p hp
    rw [one_mul,Directions.mem_roots hm.pos,Directions.mem_roots hm.pos,hall p hp,mul_pow,
      hy p hp]
    rcases ht with rfl|rfl
    · simp
    rw [hm.neg_one_pow]
    norm_num
  have hle := torsion_twin_odd_scaled hm.pos hm one_ne_zero ht.ne Q.hd Q.hf
    (by norm_num : (-1:ℂ) ≠ 0) hsc (fun p h => (Q.rect (hp p h)).mp (he p h).2)
  norm_num at hle
  omega

end Dyadic.Quad

end Directions.Biquad
