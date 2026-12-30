module

public import Lift30.Background.Rigidity.ShellTilingOperators

/-!
# Prime powers of commuting translation operators modulo the prime
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell.Flow

open scoped Classical Pointwise
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B T V : Finset G}
  {x y z a b c : G} {n k l p i j N r : ℕ}
variable {f g : FieldFn G}
omit [DecidableEq G]

omit [CommGroup G] in
theorem add_prime {X Y : Op G} (hp : p.Prime) (h : Commute X Y)
    (f : FieldFn G) (x : G) :
    ((X+Y)^p) f x ≡ (X^p) f x+(Y^p) f x [ZMOD (p:ℤ)] := by
  obtain ⟨R,he⟩ := Commute.exists_add_pow_prime_eq hp h
  rw [he,Int.modEq_iff_dvd]
  simp only [LinearMap.add_apply,Pi.add_apply,mul_apply_eq_comp,natCast_apply_eq_smul,
    Pi.smul_apply]
  rw [nsmul_eq_mul]
  refine ⟨-X (Y (R f)) x,?_⟩
  ring

theorem prime_scan (V : Finset G) (k : ℕ) (hp : p.Prime)
    (f : FieldFn G) (x : G) :
    ((scan V k)^p) f x ≡ scan V (k*p) f x [ZMOD (p:ℤ)] := by
  induction V using Finset.induction_on with
  | empty =>
    rw [scan,scan,sum_empty,sum_empty,zero_pow hp.ne_zero]
  | @insert a V ha ih =>
    have h : Commute (step (a^k)) (scan V k) :=
      Commute.sum_right _ _ _ (fun _ _ => commute_step ..)
    have he (t) : scan (insert a V) t=step (a^t)+scan V t := by rw [scan,sum_insert ha];rfl
    rw [he,he,LinearMap.add_apply,Pi.add_apply]
    have ht := add_prime hp h f x
    rw [step_pow,←pow_mul] at ht
    exact ht.trans (ih.add_left _)

theorem odd_prime_scan (V : Finset G) (k : ℕ) (hp : p.Prime) (ho : Odd p)
    (f : FieldFn G) (x : G) :
    ((2*scan V k-1)^p) f x ≡ 2*scan V (k*p) f x-f x [ZMOD (p:ℤ)] := by
  let X := scan V k
  have h₁ := add_prime hp (Commute.neg_one_right (X+X)) f x
  have h₂ := add_prime hp (Commute.refl X) f x
  have h₃ := prime_scan V k hp f x
  rw [ho.neg_one_pow,LinearMap.neg_apply,Pi.neg_apply] at h₁
  rw [two_mul,two_mul,sub_eq_add_neg,sub_eq_add_neg]
  exact h₁.trans ((h₂.trans (h₃.add h₃)).add_right _)

end Shell.Flow

end Directions
