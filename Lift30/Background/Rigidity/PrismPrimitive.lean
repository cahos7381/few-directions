module

public import Lift30.Background.Rigidity.PrismLift

/-!
# Canonical primitive step on the exceptional pair of cosets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}

theorem step_value (hd : 0<d) (hv : IsPrimitiveRoot v (2*d)) :
    v^(d-1) = -v⁻¹ := by
  have hn := hv.ne_zero (by omega)
  apply mul_right_cancel₀ hn
  rw [←pow_succ,Nat.sub_add_cancel hd,half_neg hv hd,neg_mul,inv_mul_cancel₀ hn]

theorem step_primitive (hd : 0<d) (ho : Odd d) (hv : IsPrimitiveRoot v (2*d)) :
    IsPrimitiveRoot (v^(d-1)) d := by
  rw [step_value hd hv]
  refine (IsPrimitiveRoot.iff hd).mpr ⟨?_,?_⟩
  · rw [ho.neg_pow,inv_pow,half_neg hv hd];norm_num
  intro i hi hil he
  have hp : IsPrimitiveRoot (v^2) d := hv.pow (by omega) rfl
  apply hp.inv.pow_ne_one_of_pos_of_lt hi.ne' hil
  have he' := congrArg (fun z : ℂ => z^2) he
  change ((-v⁻¹)^i)^2=(1:ℂ)^2 at he'
  rwa [←pow_mul,mul_comm i 2,pow_mul,neg_sq,inv_pow,one_pow] at he'

theorem unstep (hd : 0<d) (ho : Odd d) (hg : IsPrimitiveRoot δ d) :
    IsPrimitiveRoot (-δ⁻¹) (2*d) := by
  have ht : (-δ⁻¹)^d= -1 := by rw [ho.neg_pow,inv_pow,hg.pow_eq_one,inv_one]
  refine (IsPrimitiveRoot.iff (by omega : 0<2*d)).mpr ⟨?_,?_⟩
  · rw [pow_mul',ht,neg_sq,one_pow]
  intro i hi hi' he
  have hp : IsPrimitiveRoot ((-δ⁻¹)^2) d := by
    rw [neg_sq]
    exact hg.inv.pow_of_coprime _ (Nat.coprime_two_left.mpr ho)
  have hh : d∣i := hp.dvd_of_pow_eq_one _ (by rw [←pow_mul,mul_comm,pow_mul,he,one_pow])
  obtain ⟨l,hl⟩ := hh
  have hn : 1≤l := Nat.pos_of_mul_pos_left (show 0<d*l by omega)
  have hm : l<2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=d)
    rw [←hl,mul_comm d 2]
    exact hi'
  rw [show l=1 by omega,mul_one] at hl
  rw [hl,ht] at he
  norm_num at he

theorem unstep_value (hd : 0<d) (ho : Odd d) (hg : IsPrimitiveRoot δ d) :
    (-δ⁻¹)^(d-1)=δ := by
  rw [step_value hd (unstep hd ho hg),inv_neg,inv_inv,neg_neg]

end Turn.Rim

end Directions
