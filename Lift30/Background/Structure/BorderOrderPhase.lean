module

public import Lift30.Background.Results.JamisonBorderType

/-!
# Canonical half-circle representatives of a finite step
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


def base (N : ℕ) := Complex.exp (2*(pi:ℂ)*I/N)

theorem base_prim (hN : 0<N) : IsPrimitiveRoot (base N) N :=
  Complex.isPrimitiveRoot_exp N hN.ne'

theorem base_unit (hN : 0<N) (i : ℕ) : ‖base N^i‖=1 := by
  rw [norm_pow,(base_prim hN).norm'_eq_one hN.ne',one_pow]

theorem base_angle (hN : 0<N) (hi : 2*i≤N) :
    angle (base N^i)=2*(i:ℝ)*pi/N := by
  have he : base N^i=Complex.exp (((2*(i:ℝ)*pi/N:ℝ):ℂ)*I) := by
    rw [base,←Complex.exp_natCast_mul]
    push_cast
    congr 1
    ring
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have h₁ : 0≤2*(i:ℝ)*pi/N := by positivity
  have h₂ : 2*(i:ℝ)*pi/N≤pi := by
    apply (div_le_iff₀ hn).mpr
    have h : 2*(i:ℝ)≤N := by exact_mod_cast hi
    nlinarith [Real.pi_pos]
  rw [he,angle,Complex.arg_exp_mul_I,(toIocMod_eq_self _).mpr,abs_of_nonneg h₁]
  exact ⟨by linarith [Real.pi_pos],by linarith⟩

theorem base_repr (hN : 0<N) (h : w^N=1) :
    ∃ i, 2*i≤N ∧ (w=base N^i ∨ w=(base N^i)⁻¹) := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨j,hj,rfl⟩ := (base_prim hN).eq_pow_of_pow_eq_one h
  by_cases hh : 2*j≤N
  · exact ⟨j,hh,.inl rfl⟩
  refine ⟨N-j,by omega,.inr (eq_inv_of_mul_eq_one_left ?_)⟩
  rw [←pow_add,Nat.add_sub_of_le hj.le,(base_prim hN).pow_eq_one]

theorem same_index (hN : 0<N) (hi : 2*i≤N) (hj : 2*j≤N)
    (he : (base N^i).re=(base N^j).re) : i=j := by
  rcases (cos_iff (base_unit hN i) (base_unit hN j)).mp he with h|h
  · have hd : Distinct (base N) N := fun _ ha hl =>
      (base_prim hN).pow_ne_one_of_pos_of_lt ha.ne' hl
    exact hd.inj ((base_prim hN).ne_zero hN.ne') (by omega) (by omega) h
  have hh : N∣i+j := (base_prim hN).dvd_of_pow_eq_one _ (by
    rw [pow_add,h,inv_mul_cancel₀ (pow_ne_zero _ ((base_prim hN).ne_zero hN.ne'))])
  by_cases h' : i+j=0
  · omega
  have := Nat.le_of_dvd (by omega) hh
  omega

theorem integer_even (hN : 0<N) (hi : 2*i≤N) :
    (q:ℝ)*angle (base N^i)<pi ↔ 2*q*i<N := by
  rw [base_angle hN hi,←mul_div_assoc,div_lt_iff₀ (by positivity)]
  have he : (q:ℝ)*(2*i*pi)<pi*N ↔ 2*(q:ℝ)*i<N := by
    rw [show (q:ℝ)*(2*i*pi)=pi*(2*q*i) by ring,mul_lt_mul_iff_right₀ Real.pi_pos]
  rw [he]
  exact_mod_cast Iff.rfl

theorem integer_odd (hN : 0<N) (hi : 2*i≤N) :
    (n:ℝ)*(pi-angle (base N^i))<pi ↔ n*(N-2*i)<N := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have ht : ((N-2*i:ℕ):ℝ)=(N:ℝ)-2*i := by rw [Nat.cast_sub hi];push_cast;rfl
  rw [base_angle hN hi,show pi-2*(i:ℝ)*pi/N=pi*((N-2*i:ℕ):ℝ)/N by
    rw [ht];field_simp,←mul_div_assoc,div_lt_iff₀ hn,
    show (n:ℝ)*(Real.pi*((N-2*i:ℕ):ℝ))=Real.pi*(n*((N-2*i:ℕ):ℝ)) by ring,
    mul_lt_mul_iff_right₀ Real.pi_pos]
  exact_mod_cast Iff.rfl

end Turn.Margin

end Directions
