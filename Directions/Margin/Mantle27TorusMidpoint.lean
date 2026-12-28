module

public import Directions.Margin.Mantle27TorusAnchoredRow

/-!
# Integral coefficients on the intermediate product coset
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad

variable {Q : Quad} {S : Finset (ℂ × ℂ)} {h : ℕ} {x y z t u v g : ℂ}

theorem coeff_mem (hi : Q.Integral) : Q.d ∈ O ∧ Q.e ∈ O ∧ Q.f ∈ O := by
  let z := Apex.edge 3
  have hz : IsPrimitiveRoot z 3 := Apex.edge_root (by decide)
  have hw := hz.pow_eq_one
  obtain ⟨hz',hz'',hn⟩ := signed_mem (by decide : 0 < 3) hw (.inl rfl)
  have h₁ := root_minus_inv (by decide : Odd 3) hw (hz.ne_one (by decide))
  have hf : Q.f ∈ O := by simpa [poly_eval] using hi 0 O.zero_mem
  have hu := O.sub_mem (hi 1 O.one_mem) hf
  have hv := O.mul_mem (O.sub_mem (hi z hz') hf) hz''
  have hd : Q.d ∈ O := by
    have hx := sub_ne_zero.mpr (hz.ne_one (by decide))
    convert O.mul_mem (O.sub_mem hv hu) h₁ using 1
    rw [poly_eval,poly_eval]
    field_simp
    ring
  refine ⟨hd,?_,hf⟩
  convert O.sub_mem hu hd using 1
  rw [poly_eval]
  ring

theorem sq_mem (h : x^2 ∈ O) : x ∈ O := by
  obtain ⟨n,hn,h⟩ := h
  refine ⟨n,hn,IsIntegral.of_pow (by decide : 0 < 2) ?_⟩
  rw [mul_pow,sq (n:ℂ),mul_assoc]
  exact (isIntegral_natCast n).mul h

theorem midpoint (hg : g ≠ 0)
    (h₁ : (Q.shift (1:ℂ)⁻¹ (inv_ne_zero one_ne_zero)).Integral)
    (h₂ : (Q.shift (g^2)⁻¹ (inv_ne_zero (pow_ne_zero _ hg))).Integral) :
    (Q.shift g⁻¹ (inv_ne_zero hg)).Integral := by
  obtain ⟨ha,hb,hc⟩ := coeff_mem h₁
  obtain ⟨hd,_,hf⟩ := coeff_mem h₂
  simp only [shift,inv_one,div_one,mul_one] at ha hb hc hd hf
  have hu : Q.d/g⁻¹ ∈ O := by
    apply sq_mem
    convert O.mul_mem ha hd using 1
    field_simp
  have hv : Q.f*g⁻¹ ∈ O := by
    apply sq_mem
    convert O.mul_mem hc hf using 1
    field_simp
  intro z hz
  rw [poly_eval]
  exact O.add_mem (O.add_mem (O.mul_mem hu (O.pow_mem hz 2)) (O.mul_mem hb hz)) hv

theorem joint_even (r : Q.Row S h u v)
    (hi : (Q.shift v⁻¹ (inv_ne_zero (unit_ne r.ynorm))).Integral)
    (hj : Q.Joint S) : Q.e/2 ∈ O := by
  obtain ⟨p,hp,hg⟩ := hj
  have hv := inv_ne_zero (unit_ne r.ynorm)
  obtain ⟨h₃,h₄,h₅⟩ := P_root r.pos (r.scales p hp).2
  exact (Q.shift v⁻¹ hv).both_even hi h₅ h₃ h₄
    ((Q.shift_iff hv).mpr (r.law p hp)) (by rw [← mul_neg];exact (Q.shift_iff hv).mpr hg)

end Dyadic.Quad

end Directions.Biquad
