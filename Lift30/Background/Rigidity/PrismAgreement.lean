module

public import Lift30.Background.Rigidity.PrismNormal

/-!
# Two cuts agree on both exceptional cosets and are constant on every other coset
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

namespace Pair
variable (f : Pair S r d δ)
include f

theorem reflection (h : Pair T r d δ) (hx : x∈roots (2*r*d))
    (he : x∈S ↔ x∈T) (ha : a=1 ∨ a=δ) : a/x∈S ↔ a/x∈T := by
  have hs : a∈absent S (2*r*d) := ha.elim (fun h => h.symm ▸ f.first)
    (fun h => h.symm ▸ f.last)
  have ht : a∈absent T (2*r*d) := ha.elim (fun e => e.symm ▸ h.first)
    (fun e => e.symm ▸ h.last)
  by_cases h' : x*x=a
  · rw [←h',mul_div_cancel_right₀ _ (unit_ne (roots_unit f.hp hx))];exact he
  rw [f.border.toggle hs hx h',h.border.toggle ht hx h',he]

theorem next_same (h : Pair T r d δ) (hx : x∈roots (2*r*d))
    (he : x∈S ↔ x∈T) : δ*x∈S ↔ δ*x∈T := by
  have hq := f.reflection h hx he (a:=1) (.inl rfl)
  have hy := div_root f.hp (one_mem_roots f.hp) hx
  have hr := f.reflection h hy hq (a:=δ) (.inr rfl)
  rwa [div_div_eq_mul_div,div_one] at hr

theorem constant_step (hx : x∈roots (2*r*d)) (ho : (x^d)^2≠1) :
    δ*x∈S ↔ x∈S := by
  have he : x*x≠1 := by
    intro ht
    exact ho (by rw [←pow_mul,mul_comm,pow_mul,sq,ht,one_pow])
  have hn : (1/x)*(1/x)≠δ := by
    intro ht
    have hv := f.step.pow_eq_one
    rw [←ht,div_mul_div_comm,one_mul,div_pow,one_pow,one_div,inv_eq_one] at hv
    exact ho (by rw [←pow_mul,mul_comm,pow_mul,sq,hv])
  have hy := div_root f.hp (one_mem_roots f.hp) hx
  have hl := f.border.toggle f.last hy hn
  rwa [div_div_eq_mul_div,div_one,f.border.toggle f.first hx he,not_not] at hl

theorem all_steps (hx : x∈roots (2*r*d)) (i : ℕ) : δ^i*x∈roots (2*r*d) := by
  induction i with
  | zero => rw [pow_zero,one_mul];exact hx
  | succ i ih => rw [pow_succ',mul_assoc δ];exact mul_mem_roots f.hp f.second ih

theorem reach (hx : x∈roots (2*r*d)) (he : y^d=x^d) : ∃ i, δ^i*x=y := by
  let : NeZero d := ⟨f.pos.ne'⟩
  have hn := unit_ne (roots_unit f.hp hx)
  have hv : (y/x)^d=1 := by rw [div_pow,he,div_self (pow_ne_zero _ hn)]
  obtain ⟨i,-,hh⟩ := f.step.eq_pow_of_pow_eq_one hv
  exact ⟨i,(eq_div_iff hn).mp hh⟩

theorem constant (hx : x∈roots (2*r*d)) (ho : (x^d)^2≠1) (he : y^d=x^d) :
    y∈S ↔ x∈S := by
  obtain ⟨i,rfl⟩ := f.reach hx he
  clear he
  induction i with
  | zero => rw [pow_zero,one_mul]
  | succ i ih =>
    rw [pow_succ',mul_assoc,f.constant_step (f.all_steps hx i) (by
      rw [mul_pow,←pow_mul,mul_comm i,pow_mul,f.step.pow_eq_one,one_pow,one_mul];exact ho),ih]

theorem same (h : Pair T r d δ) (hx : x∈roots (2*r*d)) (hs : x∈S ↔ x∈T)
    (he : y^d=x^d) : y∈S ↔ y∈T := by
  obtain ⟨i,rfl⟩ := f.reach hx he
  clear he
  induction i with
  | zero => rw [pow_zero,one_mul];exact hs
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    exact f.next_same h (f.all_steps hx i) ih

theorem core (h : Pair T r d δ) (he : (y^d)^2=1) : y∈S ↔ y∈T := by
  rcases sq_eq_one_iff.mp he with hx|hx
  · exact f.same h (one_mem_roots f.hp) (iff_of_true f.one h.one) (by rw [hx,one_pow])
  exact f.same h (f.border.partner (one_mem_roots f.hp)) (iff_of_true f.anti h.anti)
    (by rw [hx,f.odd.neg_one_pow])

end Pair

end Turn.Rim

end Directions
