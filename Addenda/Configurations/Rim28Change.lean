module

public import Addenda.Configurations.Rim28Two

/-!
# Interpolation of the difference of two quartic tests
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical ComplexConjugate

namespace Directions.Rim28

open Biquad Biquad.Dyadic Biquad.Dyadic.Quad Directions.Torsion

variable {h : ℕ} {S T : Finset (ℂ × ℂ)} {Q : Quad}
  {a b c d e f D t y z : ℂ}


theorem distinct_fourth {x : ℂ} (ho : Odd h) (ht : Sign t)
    (hx : x^h = t) (hy : y^h = t) (he : x ≠ y) :
    x^4 ≠ y^4 ∧ (x^4-y^4)⁻¹ ∈ O := by
  have hg : x^2 ≠ y^2 := by
    intro h
    have hm := (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left he
    rw [hm,ho.neg_pow,hy] at hx
    exact ht.ne (neg_eq_self.mp hx)
  have hw : x^4 ≠ y^4 := by
    intro hh₀
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,pow_mul] at hh₀
    have hh := congrArg (fun a : ℂ => a^h) ((sq_eq_sq_iff_eq_or_eq_neg.mp hh₀).resolve_left hg)
    change (x^2)^h = (-(y^2))^h at hh
    rw [ho.neg_pow,pow_right_comm,pow_right_comm y,hy,hx,Frame.sq_sign ht] at hh
    norm_num at hh
  have hj : t^4 = 1 := by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Frame.sq_sign ht,one_pow]
  exact ⟨hw,separated ho (.inl rfl) (by rw [pow_right_comm,hx,hj])
    (by rw [pow_right_comm,hy,hj]) hw⟩

theorem change_test {x : ℂ} (ho : Odd h) (ht : Sign (-t))
    (hx : x^h = -t) (hy : y^h = -t) (he : x ≠ y)
    (hl : ∀ z ∈ O, (Q.quarticTest a b c 1 t).eval z ∈ O)
    (hf : (Q.quarticTest a b c 1 (-t)).eval x ∈ O)
    (hg : (Q.quarticTest a b c 1 (-t)).eval y ∈ O) :
    ∀ z ∈ O, (Q.quarticTest a b c 1 (-t)).eval z ∈ O := by
  intro z hz
  have hxm := (signed_mem ho.pos hx ht).1
  have hym := (signed_mem ho.pos hy ht).1
  obtain ⟨hn,hi⟩ := distinct_fourth ho ht hx hy he
  have hu := O.sub_mem (hl x hxm) hf
  have hv := O.sub_mem (hl y hym) hg
  have hw := O.mul_mem (O.mul_mem (O.sub_mem hu hv) hi)
    (O.sub_mem (O.pow_mem hz 4) (O.pow_mem hym 4))
  convert O.sub_mem (hl z hz) (O.add_mem hv hw) using 1
  simp only [quarticTest_eval]
  have hh := sub_ne_zero.mpr hn
  field_simp
  ring

end Directions.Rim28
